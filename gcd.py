"""
GCD via Euclid's algorithm with loop invariant verification.

Loop invariant: gcd(a, b) == gcd(a0, b0)  and  a >= 0  and  b >= 0

Three proof obligations:
  1. init        => invariant  (invariant holds before the first iteration)
  2. inductivity              (if invariant holds and loop continues, it holds after one step)
  3. invariant   => correct   (when loop exits, the invariant gives us the answer)
"""

import math


# ---------------------------------------------------------------------------
# Core algorithm
# ---------------------------------------------------------------------------

def gcd_euclid(a: int, b: int) -> int:
    """Return gcd(a, b) using Euclid's subtraction-free (division) algorithm."""
    if a < 0 or b < 0:
        raise ValueError("inputs must be non-negative")
    while b != 0:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------------------
# Invariant helpers
# ---------------------------------------------------------------------------

def invariant(a: int, b: int, a0: int, b0: int) -> bool:
    """
    Loop invariant predicate:
      gcd(a, b) == gcd(a0, b0)  and  a >= 0  and  b >= 0
    """
    return math.gcd(a, b) == math.gcd(a0, b0) and a >= 0 and b >= 0


# ---------------------------------------------------------------------------
# Proof obligation 1 – Initialisation: init => invariant
# ---------------------------------------------------------------------------

def check_init(a0: int, b0: int) -> bool:
    """
    Before the loop starts a == a0 and b == b0.
    The invariant must hold with these initial values.
    """
    return invariant(a0, b0, a0, b0)


# ---------------------------------------------------------------------------
# Proof obligation 2 – Inductivity: invariant is preserved by one loop step
# ---------------------------------------------------------------------------

def check_inductive_step(a: int, b: int, a0: int, b0: int) -> bool:
    """
    Assume:  invariant(a, b, a0, b0)  and  b != 0   (loop continues)
    One Euclidean step:  a' = b,  b' = a mod b
    Show:    invariant(a', b', a0, b0)
    """
    if not invariant(a, b, a0, b0):
        return False          # pre-condition not met – skip
    if b == 0:
        return True           # loop would not execute; nothing to check here

    a_new, b_new = b, a % b
    return invariant(a_new, b_new, a0, b0)


# ---------------------------------------------------------------------------
# Proof obligation 3 – Correctness: invariant ∧ ¬loop-condition => correct result
# ---------------------------------------------------------------------------

def check_postcondition(a: int, b: int, a0: int, b0: int) -> bool:
    """
    When the loop exits, b == 0 (loop condition is false).
    The invariant then gives:  gcd(a, 0) == a == gcd(a0, b0).
    """
    if not invariant(a, b, a0, b0):
        return False
    if b != 0:
        return True           # loop hasn't exited yet – nothing to check here
    # At exit: a should equal gcd(a0, b0)
    return a == math.gcd(a0, b0)


# ---------------------------------------------------------------------------
# Test-bench helpers
# ---------------------------------------------------------------------------

class TestResult:
    def __init__(self, name: str, passed: bool, detail: str = ""):
        self.name = name
        self.passed = passed
        self.detail = detail

    def __str__(self):
        status = "PASS" if self.passed else "FAIL"
        line = f"  [{status}] {self.name}"
        if self.detail:
            line += f" — {self.detail}"
        return line


results: list[TestResult] = []


def run_test(name: str, condition: bool, detail: str = ""):
    results.append(TestResult(name, condition, detail))


# ---------------------------------------------------------------------------
# Testbench 1 – Functional correctness
# ---------------------------------------------------------------------------

FUNCTIONAL_CASES = [
    (0,  0,  0),
    (0, 12, 12),
    (12, 0, 12),
    (1,  1,  1),
    (6, 10,  2),
    (10, 6,  2),
    (7, 13,  1),
    (48, 18, 6),
    (100, 75, 25),
    (270, 192, 6),
    (1071, 462, 21),
    (1000000, 999999, 1),
    (2 ** 20, 2 ** 15, 2 ** 15),
]

def run_functional_tests():
    print("\n=== Testbench 1: Functional Correctness ===")
    for a0, b0, expected in FUNCTIONAL_CASES:
        got = gcd_euclid(a0, b0)
        ok = got == expected
        run_test(
            f"gcd({a0}, {b0})",
            ok,
            f"expected {expected}, got {got}" if not ok else f"= {got}",
        )


# ---------------------------------------------------------------------------
# Testbench 2 – Invariant proof obligations
# ---------------------------------------------------------------------------

INVARIANT_CASES = [
    (0,  0),
    (6, 10),
    (48, 18),
    (1071, 462),
    (2 ** 20, 2 ** 15),
    (7, 1),
    (100, 75),
]

def run_invariant_tests():
    print("\n=== Testbench 2: Loop Invariant Proof Obligations ===")

    for a0, b0 in INVARIANT_CASES:
        label = f"(a0={a0}, b0={b0})"

        # --- Obligation 1: initialisation ---
        ok_init = check_init(a0, b0)
        run_test(f"Init => invariant {label}", ok_init)

        # --- Obligations 2 & 3: trace the algorithm step by step ---
        a, b = a0, b0
        step = 0
        all_inductive = True
        while b != 0:
            ok_step = check_inductive_step(a, b, a0, b0)
            if not ok_step:
                all_inductive = False
                run_test(
                    f"Inductive step {label} iter {step}",
                    False,
                    f"a={a}, b={b} -> invariant broken after step",
                )
            a, b = b, a % b
            step += 1

        run_test(f"Inductivity {label} ({step} steps)", all_inductive)

        # --- Obligation 3: post-condition ---
        # After loop, a holds gcd; b == 0
        ok_post = check_postcondition(a, b, a0, b0)
        run_test(f"Invariant => correctness {label}", ok_post,
                 f"result a={a}, gcd={math.gcd(a0,b0)}")


# ---------------------------------------------------------------------------
# Testbench 3 – Edge / boundary cases
# ---------------------------------------------------------------------------

def run_edge_tests():
    print("\n=== Testbench 3: Edge Cases ===")

    # gcd(n, n) == n
    for n in [1, 7, 100, 2**16]:
        got = gcd_euclid(n, n)
        run_test(f"gcd({n},{n})=={n}", got == n, f"got {got}")

    # gcd(1, n) == 1
    for n in [1, 2, 1000000]:
        got = gcd_euclid(1, n)
        run_test(f"gcd(1,{n})==1", got == 1, f"got {got}")

    # commutativity: gcd(a,b) == gcd(b,a)
    for a, b in [(12, 8), (270, 192), (1071, 462)]:
        g1, g2 = gcd_euclid(a, b), gcd_euclid(b, a)
        run_test(f"commutative gcd({a},{b})", g1 == g2, f"{g1} vs {g2}")

    # ValueError on negative input
    for a, b in [(-1, 5), (5, -1), (-3, -4)]:
        try:
            gcd_euclid(a, b)
            run_test(f"ValueError for ({a},{b})", False, "no exception raised")
        except ValueError:
            run_test(f"ValueError for ({a},{b})", True)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    run_functional_tests()
    run_invariant_tests()
    run_edge_tests()

    print("\n=== Summary ===")
    passed = sum(1 for r in results if r.passed)
    failed = sum(1 for r in results if not r.passed)

    for r in results:
        print(r)

    print(f"\nTotal: {len(results)}  |  Passed: {passed}  |  Failed: {failed}")
    if failed == 0:
        print("All tests passed.")
    else:
        print(f"{failed} test(s) FAILED.")


if __name__ == "__main__":
    main()
