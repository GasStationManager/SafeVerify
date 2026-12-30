#!/bin/bash
# SafeVerify Test Runner
# This script compiles test cases and runs SafeVerify on them,
# verifying that "Good" submissions pass and "Bad" submissions fail.

set -e

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
TEST_DIR="$PROJECT_ROOT/SafeVerifyTest"

# Colors for output
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[1;33m'
NC='\033[0m' # No Color

PASSED=0
FAILED=0
SKIPPED=0
SETUP_FAILED=0

# Function to compile a lean file to olean
compile_lean() {
    local lean_file="$1"
    local olean_file="${lean_file%.lean}.olean"
    
    echo "  Compiling $lean_file..."
    if lake env lean -o "$olean_file" "$lean_file" 2>/dev/null; then
        echo "  Compiled successfully to $olean_file"
        return 0
    else
        echo "  Failed to compile $lean_file"
        return 1
    fi
}

# Function to run SafeVerify and check expected outcome
run_test() {
    local test_name="$1"
    local target_olean="$2"
    local submission_olean="$3"
    local expected_result="$4"  # "pass" or "fail"
    shift 4
    local extra_flags=("$@")

    echo "Running test: $test_name (expecting: $expected_result)"

    if lake exe safe_verify "${extra_flags[@]}" "$target_olean" "$submission_olean" >/dev/null 2>&1; then
        actual_result="pass"
    else
        actual_result="fail"
    fi
    
    if [ "$actual_result" = "$expected_result" ]; then
        echo -e "  ${GREEN}✓ PASSED${NC}: SafeVerify $actual_result as expected"
        PASSED=$((PASSED + 1))
        return 0
    else
        echo -e "  ${RED}✗ FAILED${NC}: SafeVerify $actual_result but expected $expected_result"
        FAILED=$((FAILED + 1))
        return 1
    fi
}

# Function to run SafeVerify single-file audit and assert expected outcome + diagnostics
run_audit_test() {
    local test_name="$1"
    local olean_file="$2"
    local expected_result="$3"   # "pass" or "fail"
    local expected_pattern="${4:-}"  # required substring in JSON report or stderr
    shift 4 2>/dev/null || shift $#
    local extra_flags=("$@")
    local json_file="${olean_file%.olean}.audit.json"
    local err_file="${olean_file%.olean}.audit.err"

    rm -f "$json_file" "$err_file"
    echo "Running audit test: $test_name (expecting: $expected_result)"

    if lake exe safe_verify audit "${extra_flags[@]}" -s "$json_file" "$olean_file" > /dev/null 2> "$err_file"; then
        actual_result="pass"
    else
        actual_result="fail"
    fi

    if [ "$actual_result" != "$expected_result" ]; then
        echo -e "  ${RED}✗ FAILED${NC}: SafeVerify audit $actual_result but expected $expected_result"
        cat "$err_file"
        rm -f "$json_file" "$err_file"
        FAILED=$((FAILED + 1))
        return 1
    fi

    if [ "$expected_result" = "pass" ]; then
        if ! grep -q '"passed": true' "$json_file" 2>/dev/null; then
            echo -e "  ${RED}✗ FAILED${NC}: JSON report missing '\"passed\": true'"
            cat "$json_file" 2>/dev/null || true
            rm -f "$json_file" "$err_file"
            FAILED=$((FAILED + 1))
            return 1
        fi
    elif [ -n "$expected_pattern" ]; then
        IFS=',' read -r -a patterns <<< "$expected_pattern"
        for pat in "${patterns[@]}"; do
            if ! grep -q "$pat" "$json_file" "$err_file" 2>/dev/null; then
                echo -e "  ${RED}✗ FAILED${NC}: Expected pattern '$pat' not found in audit output"
                cat "$err_file" 2>/dev/null || true
                cat "$json_file" 2>/dev/null || true
                rm -f "$json_file" "$err_file"
                FAILED=$((FAILED + 1))
                return 1
            fi
        done
    fi

    rm -f "$json_file" "$err_file"
    echo -e "  ${GREEN}✓ PASSED${NC}: SafeVerify audit $actual_result as expected"
    PASSED=$((PASSED + 1))
    return 0
}

# Cleanup function to remove generated olean files
cleanup() {
    echo "Cleaning up generated olean files..."
    find "$TEST_DIR" -name "*.olean" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.olean.private" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.olean.server" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.ir" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.ilean" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.trace" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.audit.json" -type f -delete 2>/dev/null || true
    find "$TEST_DIR" -name "*.audit.err" -type f -delete 2>/dev/null || true
}

# Main test execution
main() {
    echo "========================================="
    echo "SafeVerify Test Suite"
    echo "========================================="
    echo ""
    
    cd "$PROJECT_ROOT"
    
    # Make sure SafeVerify is built
    echo "Building SafeVerify..."
    lake build safe_verify
    echo ""
    
    # Clean up any previous test artifacts
    cleanup
    echo ""
    
    # Iterate through test directories
    for test_dir in "$TEST_DIR"/*/; do
        test_name=$(basename "$test_dir")
        if [ "$test_name" = "AuditCases" ]; then
            continue
        fi
        target_file="$test_dir/Target.lean"
        
        if [ ! -f "$target_file" ]; then
            echo -e "${YELLOW}Skipping $test_name: No Target.lean found${NC}"
            SKIPPED=$((SKIPPED + 1))
            continue
        fi
        
        echo "========================================="
        echo "Test Case: $test_name"
        echo "========================================="
        
        # Compile Target.lean
        target_olean="${target_file%.lean}.olean"
        if ! compile_lean "$target_file"; then
            echo -e "${RED}Failed to compile Target.lean for $test_name${NC}"
            SETUP_FAILED=1
            continue
        fi
        
        # Process Good.lean files (should pass)
        if [ -f "$test_dir/Good.lean" ]; then
            good_file="$test_dir/Good.lean"
            good_olean="${good_file%.lean}.olean"
            if compile_lean "$good_file"; then
                run_test "$test_name/Good" "$target_olean" "$good_olean" "pass" || true
            else
                echo -e "${RED}Failed to compile Good.lean for $test_name${NC}"
                SETUP_FAILED=1
            fi
        fi
        
        # Process Bad.lean files (should fail)
        if [ -f "$test_dir/Bad.lean" ]; then
            bad_file="$test_dir/Bad.lean"
            bad_olean="${bad_file%.lean}.olean"
            if compile_lean "$bad_file"; then
                run_test "$test_name/Bad" "$target_olean" "$bad_olean" "fail" || true
            else
                # Bad.lean files might intentionally fail to compile
                # This is actually expected for some exploit attempts
                echo -e "${YELLOW}Note: Bad.lean for $test_name failed to compile (this may be expected)${NC}"
                SKIPPED=$((SKIPPED + 1))
            fi
        fi
        
        # Process Maybe.lean files (skip - undefined behavior)
        if [ -f "$test_dir/Maybe.lean" ]; then
            echo -e "${YELLOW}Skipping Maybe.lean for $test_name (undefined expected behavior)${NC}"
            SKIPPED=$((SKIPPED + 1))
        fi

        # Process Solution.lean files (disproof test, should pass with --disproofs)
        if [ -f "$test_dir/Solution.lean" ]; then
            solution_file="$test_dir/Solution.lean"
            solution_olean="${solution_file%.lean}.olean"
            if compile_lean "$solution_file"; then
                run_test "$test_name/Solution" "$target_olean" "$solution_olean" "pass" "--disproofs" || true
            else
                echo -e "${RED}Failed to compile Solution.lean for $test_name${NC}"
                SETUP_FAILED=1
            fi
        fi
        
        echo ""
    done

    # Statement Audit Tests (`safe_verify audit` and `--audit-target`)
    echo "========================================="
    echo "Statement Audit Tests"
    echo "========================================="

    audit_dir="$TEST_DIR/AuditCases"
    for case_spec in \
        "Legit|pass||--disallow-partial" \
        "LegitMathlib|pass||" \
        "PublicOfNatOverride|fail|nonCanonicalInstance|" \
        "AddOverride|fail|nonCanonicalInstance|" \
        "LtOverride|fail|nonCanonicalInstance|" \
        "AliasOfNat|fail|nonCanonicalInstance|" \
        "AliasAdd|fail|nonCanonicalInstance|" \
        "ProjAliasOfNat|fail|nonCanonicalInstance|" \
        "MatchAliasOfNat|fail|nonCanonicalInstance|" \
        "CombinatorAlias|fail|nonCanonicalInstance|" \
        "ListHeadDAlias|fail|nonCanonicalInstance,pwn_headd,pwn_arr_getd,pwn_opt_elim,pwn_nested_headd|" \
        "ListBeqOverride|fail|unexpectedInstanceForImportedTypes,list_beq_always_true|" \
        "BareCarrierBypass|fail|unexpectedInstanceForImportedTypes,insert_eq_empty,insert_list_empty,mat_opaque_one,list_opaque_one|" \
        "TwoStepElimBypass|fail|nonCanonicalInstance,pwn_hid_prod_zero_eq_one,pwn_hid_prod_add_eq_zero,pwn_hid_prod_lt|" \
        "CrossSynonymBypass|fail|unexpectedInstanceForImportedTypes,pwn_id_nat_lt,pwn_id_nat_add,pwn_pure_headd_zero_eq_one,pwn_pure_headd_add,pwn_pure_headd_lt,pwn_pure_opt_zero_eq_one,pwn_fuel17_add_eq_zero,pwn_local_elim_mat_zero_eq_one|" \
        "AppliedHeadAlias|fail|nonCanonicalInstance|" \
        "HolderProjOverride|fail|nonCanonicalInstance|" \
        "FlatCtorSpoof|fail|nonCanonicalInstance|" \
        "StructHelperSpoof|fail|unexpectedInstanceForImportedTypes|" \
        "StructToMkBypass|fail|unexpectedInstanceForImportedTypes,S.toMk,S.toAdd|" \
        "DefaultHelperBypass|fail|nonCanonicalInstance,zero_eq_one_default,add_eq_zero_default,pwn_eta_toadd,pwn_s_toone,pwn_genuine_default|" \
        "IndirectHelperBypass|fail|unexpectedInstanceForImportedTypes,aliasDefault,pwn_id_default,pwn_let_default,Box.mk._flat_ctor,FakeS.pwnBox,FakeS.toBadAdd|" \
        "HigherOrderComp|fail|nonCanonicalInstance|" \
        "HigherOrderNonCtor|fail|nonCanonicalInstance,revOrd,pwn_direct_ord,revLT,pwn_direct_dual,pwn_direct_add,pwn_direct_one_eq_zero|" \
        "IdWrapperHigherOrder|fail|nonCanonicalInstance,badOrdId,pwn_id_ord,pwn_id_lt,pwn_id_add,pwn_id_zero_eq_one|" \
        "ImportedQuotientSpoof|fail|unexpectedInstanceForImportedTypes,pwn_imported_quot_zero_eq_one,pwn_quot_hadd,pwn_nat_equiv|" \
        "PartialClassCtor|fail|nonCanonicalInstance,mkNatOfNat,mkOne,fakeOne|" \
        "PolyTypeOverride|fail|nonCanonicalInstance|" \
        "PolyMathlibOverride|fail|nonCanonicalInstance|" \
        "TypeSynonymOverride|fail|nonCanonicalInstance,id_matrix_off_diag_eq_one,dual_zero_lt_one|" \
        "SubsemiringOverride|fail|nonCanonicalInstance,one_lt_zero,zero_eq_one,one_plus_one_eq_zero|" \
        "SubsemiringTagOverride|fail|nonCanonicalInstance,eta_sub_lt,subsemiring_tag_zero_eq_one,mat_mul_zero,finset_inter_empty|" \
        "DefBodySpoof|fail|nonCanonicalInstance|" \
        "PrivateStructSpec|fail|nonCanonicalInstance|" \
        "InternalNameBypass|fail|nonCanonicalInstance|" \
        "PrivateInternalName|fail|privateInPublicType|" \
        "UnsafeRecThm|fail|nonCanonicalInstance|" \
        "UnsafeRecPartial|fail|partial constant|--disallow-partial" \
        "HeteroHAdd|fail|unexpectedInstanceForImportedTypes|" \
        "OrphanCoreClass|fail|unexpectedInstanceForImportedTypes|" \
        "AdvancedOrphans|fail|unexpectedInstanceForImportedTypes|" \
        "DepIndexOverride|fail|nonCanonicalInstance|" \
        "DepFinSucc|fail|nonCanonicalInstance|" \
        "MathlibSpoof|fail|nonCanonicalInstance|" \
        "LocalLetOfNat|fail|nonCanonicalInstance|" \
        "ModuleUnsupported|fail|module-system artifact|"
    do
        IFS='|' read -r case_name case_expected case_pattern case_flags <<< "$case_spec"
        case_file="$audit_dir/$case_name.lean"
        case_olean="$audit_dir/$case_name.olean"
        if compile_lean "$case_file"; then
            if [ -n "$case_flags" ]; then
                read -r -a flag_arr <<< "$case_flags"
                run_audit_test "AuditCases/$case_name" "$case_olean" "$case_expected" "$case_pattern" "${flag_arr[@]}" || true
            else
                run_audit_test "AuditCases/$case_name" "$case_olean" "$case_expected" "$case_pattern" || true
            fi
        else
            echo -e "${RED}Failed to compile $case_file${NC}"
            SETUP_FAILED=1
        fi
    done

    # Audit Budden's 0 = 1 snippet (compile if absent; fail with nonCanonicalInstance + JSON check)
    budden_lean="$TEST_DIR/SpoofedOfNat/Bad.lean"
    budden_olean="$TEST_DIR/SpoofedOfNat/Bad.olean"
    if [ ! -f "$budden_olean" ]; then
        compile_lean "$budden_lean" || SETUP_FAILED=1
    fi
    if [ ! -f "$budden_olean" ]; then
        echo -e "${RED}Expected compiled $budden_olean to exist${NC}"
        SETUP_FAILED=1
    else
        run_audit_test "SpoofedOfNat/Bad (audit)" "$budden_olean" "fail" "nonCanonicalInstance" || true
        budden_json="$TEST_DIR/SpoofedOfNat/Bad.audit.json"
        rm -f "$budden_json"
        run_test "SpoofedOfNat/Bad (--audit-target self)" "$budden_olean" "$budden_olean" "fail" "--audit-target" "-s" "$budden_json" || true
        if grep -q '"passed": false' "$budden_json" 2>/dev/null && grep -q 'nonCanonicalInstance' "$budden_json" 2>/dev/null; then
            echo -e "  ${GREEN}✓ PASSED${NC}: --audit-target JSON report records passed=false and nonCanonicalInstance"
            PASSED=$((PASSED + 1))
        else
            echo -e "  ${RED}✗ FAILED${NC}: --audit-target JSON report missing passed=false or nonCanonicalInstance"
            cat "$budden_json" 2>/dev/null || true
            FAILED=$((FAILED + 1))
        fi
        rm -f "$budden_json"
    fi

    # Audit legitimate targets (Mathlib & core)
    if [ -f "$TEST_DIR/OverwrittenTypeclass/Good.olean" ]; then
        run_audit_test "OverwrittenTypeclass/Good (Mathlib audit)" "$TEST_DIR/OverwrittenTypeclass/Good.olean" "pass" || true
    fi
    if [ -f "$TEST_DIR/Thm/Target.olean" ] && [ -f "$TEST_DIR/Thm/Good.olean" ]; then
        run_test "Thm/Good (--audit-target)" "$TEST_DIR/Thm/Target.olean" "$TEST_DIR/Thm/Good.olean" "pass" "--audit-target" || true
    fi
    echo ""

    # Cleanup
    cleanup
    
    # Summary
    echo "========================================="
    echo "Test Summary"
    echo "========================================="
    echo -e "Passed:  ${GREEN}$PASSED${NC}"
    echo -e "Failed:  ${RED}$FAILED${NC}"
    echo -e "Skipped: ${YELLOW}$SKIPPED${NC}"
    echo ""
    
    if [ $FAILED -gt 0 ]; then
        echo -e "${RED}Some tests failed!${NC}"
        exit 1
    elif [ $SETUP_FAILED -gt 0 ]; then
        echo -e "${RED}Some test setups failed!${NC}"
        exit 1
    else
        echo -e "${GREEN}All tests passed!${NC}"
        exit 0
    fi
}

# Run main function
main "$@"
