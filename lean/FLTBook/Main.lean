import Mathlib.NumberTheory.FLT.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import FLTBook.FLTGeSeven
import FLTBook.FLTFive

/-!
# Main Theorem: Fermat's Last Theorem via Pure Arithmetic Tensor Geometry

Combines:
- Chapter 3 (`FLTBook.FLTGeSeven`): all exponents `n ≥ 7` via a single imaginary quadratic point
  `K = ℚ(√(-a^n b^n))` at band `I = [1, 3)` (zero computer search);
- Chapter 4 (`FLTBook.FLTFive` + `FLTBook.AbelFive`): exponent `n = 5` via the same quadratic ATG
  bound at `I = [1, 2.45)` (`c ≤ 7414`) plus Abel's factorization;
- Chapter 4 (`Mathlib.NumberTheory.FLT.Four` & `Three`): Fermat's descent (`n = 4`) and Euler's
  descent (`n = 3`, which also covers `n = 6` via `3 ∣ 6`).

Proves Mathlib's exact `FermatLastTheorem` statement (`∀ n ≥ 3, FermatLastTheoremFor n`)
under standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero
use of Beal's conjecture, Wiles's modularity lifting, or elliptic curves.
-/

namespace FLTBook

/-- **Fermat's Last Theorem:** for every integer `n ≥ 3`, there are no positive integers
    `a, b, c` satisfying `a ^ n + b ^ n = c ^ n`. -/
theorem fermatLastTheorem : FermatLastTheorem := by
  intro n hn
  by_cases h7 : 7 ≤ n
  · exact fermatLastTheoremFor_ge_seven h7
  · interval_cases n
    · exact fermatLastTheoremThree
    · exact fermatLastTheoremFour
    · exact fermatLastTheoremFor_five
    · exact fermatLastTheoremThree.mono (by decide)

end FLTBook
