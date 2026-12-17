/-
Chapter 3, Section 3.2 & Lemma 3.2 (Quadratic Identities, Unimodular Flags, and Gram Matrix).
Zero external dependencies; compiles under standard Lean 4 axioms only.
-/

namespace FLTBook

/-- Elements of `ℤ[√(-D)]` represented as pairs `(re, im)` for `re + im * √(-D)`. -/
structure QuadInt (D : Int) where
  re : Int
  im : Int
  deriving DecidableEq

namespace QuadInt

def add {D : Int} (z w : QuadInt D) : QuadInt D := ⟨z.re + w.re, z.im + w.im⟩
def sub {D : Int} (z w : QuadInt D) : QuadInt D := ⟨z.re - w.re, z.im - w.im⟩
def mul {D : Int} (z w : QuadInt D) : QuadInt D :=
  ⟨z.re * w.re - D * z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj {D : Int} (z : QuadInt D) : QuadInt D := ⟨z.re, -z.im⟩
def normSq {D : Int} (z : QuadInt D) : Int := z.re * z.re + D * z.im * z.im

end QuadInt

/-- The three fundamental identities (3.2) for `x0 = α - b^n`, `x1 = α + b^n`
    in `ℤ[√(-a^n b^n)]`, where `a^n + b^n = c^n`. -/
theorem quadratic_three_identities (an bn cn : Int) (heq : an + bn = cn) :
    let D := an * bn
    let x0 : QuadInt D := ⟨-bn, 1⟩
    let x1 : QuadInt D := ⟨bn, 1⟩
    QuadInt.mul x0 x1 = ⟨-(bn * cn), 0⟩ ∧
    QuadInt.add x1 x0 = ⟨0, 2⟩ ∧
    QuadInt.sub x1 x0 = ⟨2 * bn, 0⟩ ∧
    QuadInt.normSq x0 = bn * cn ∧
    QuadInt.normSq x1 = bn * cn := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [QuadInt.mul, Int.mul_one, Int.one_mul, Int.neg_mul]
    have hre : -(bn * bn) - an * bn = -(bn * cn) := by
      rw [← heq, Int.mul_add, Int.mul_comm bn an]
      omega
    have him : -bn + bn = 0 := by omega
    rw [hre, him]
  · simp only [QuadInt.add]
    have hre : bn + -bn = 0 := by omega
    rw [hre]
    rfl
  · simp only [QuadInt.sub]
    have hre : bn - -bn = 2 * bn := by omega
    have him : (1 : Int) - 1 = 0 := by omega
    rw [hre, him]
  · simp only [QuadInt.normSq, Int.mul_one]
    rw [← heq, Int.mul_add, Int.mul_comm an bn, Int.neg_mul_neg]
    omega
  · simp only [QuadInt.normSq, Int.mul_one]
    rw [← heq, Int.mul_add, Int.mul_comm an bn]
    omega

/-- Exact unimodularity (`det = 1`) of all four flags used in Proposition 3.3. -/
theorem four_flags_unimodular :
    let det (a0 a1 b0 b1 : Int) : Int := a0 * b1 - a1 * b0
    det 1 0 0 1 = 1 ∧
    det 0 1 (-1) 0 = 1 ∧
    det 1 (-1) 0 1 = 1 ∧
    det 1 1 0 1 = 1 := by
  decide

/-- Exact eigenvalues of the padded Gram matrix `Ξ = I + L^* L`:
    With `g00 = g11 = 1 + 2*bn*cn + R^2` and `g01 = 2*bn*(an - bn) + R^2`,
    its eigenvalues along `(1, 1)` and `(1, -1)` are
    `λ_+ = 1 + 4*an*bn + 2*R^2` and `λ_- = 1 + 4*bn^2`. -/
theorem gram_eigenvalues (an bn cn R : Int) (heq : an + bn = cn) :
    let g00 := 1 + 2 * bn * cn + R * R
    let g01 := 2 * bn * (an - bn) + R * R
    g00 + g01 = 1 + 4 * an * bn + 2 * (R * R) ∧
    g00 - g01 = 1 + 4 * (bn * bn) := by
  have h1 : 2 * bn * cn = 2 * (an * bn) + 2 * (bn * bn) := by
    rw [← heq, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_comm bn an]
  have h2 : 2 * bn * (an - bn) = 2 * (an * bn) - 2 * (bn * bn) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm bn an]
  have h4 : 4 * an * bn = 4 * (an * bn) := Int.mul_assoc 4 an bn
  constructor <;> omega

end FLTBook
