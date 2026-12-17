# Adversarial Lean-vs-LaTeX Audit Log

Tracking exact semantic alignment between our book prose (`book/*.tex`) and the Lean-verified theorems in `openai/math` (`math/lean/OAI/...`). Zero hand-waving; every edge case logged.

---

## Part I: Balanced Spectral Height Inequality & Quadratic FLT ($n \ge 7$)

### 1. Statement Alignment (`Theorem \ref{thm:spectral}` $\leftrightarrow$ `OAI.NumberTheory.Beal.Spectral.inequality`)
- **Lean source:** `math/lean/OAI/NumberTheory/Beal/Spectral.lean` + `SpectralBound/Inequality.lean` (compiled under standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- **Hypotheses checked 1-to-1:**
  - `K` finite Galois, totally complex number field (`Field K`, `NumberField K`, `IsGalois ℚ K`, `IsTotallyComplex K`): **MATCHES.** For our FLT proof, $K = \Q(\sqrt{-a^n b^n})$ has degree 2, Galois group $\Z/2\Z$, totally complex since $-a^n b^n < 0$.
  - `x : Fin 2 → 𝓞 K`, `x ≠ 0`: **MATCHES.** $x_0 = \sqrt{-a^n b^n} - b^n$, $x_1 = \sqrt{-a^n b^n} + b^n \in \OO_K$; $x_1 - x_0 = 2b^n \ne 0$.
  - `Flag` (`mat : Matrix (Fin 2) (Fin 2) ℤ`, `det = 1`, `0 ≤ w`, `0 ≤ c`, `d ≤ c`): **MATCHES.** All four matrices used have $\det = +1$:
    - $I_2 = \begin{pmatrix}1&0\\0&1\end{pmatrix}$ ($\det=1$)
    - $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ ($\det=1$)
    - $\begin{pmatrix}1&-1\\0&1\end{pmatrix}$ ($\det=1$)
    - $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ ($\det=1$)
  - `Flag.cross`, `Flag.pivot`, `Flag.slope`: **MATCHES** verbatim (`α 0 * z 1 - α 1 * z 0` and `z 0 * β 1 - z 1 * β 0`).
  - `Flag.Fits` (`pivot ≠ 0` and `JBound (v.embedding (slope z)) (c / log p) (d / log p)`): **MATCHES.** Note `VBound p s r` is `‖s‖ ≤ p^(-r)`, so `r = c / log p` means `‖s‖ ≤ e^(-c)`.
  - `Flag.psi` (`∫ u in band, min w (min (2*c/u - w) (d/u)) ∂(volume.map exp)`): **MATCHES.** Pushforward of Lebesgue measure under `exp` is Haar measure `du / u` on `(0, ∞)`.
  - `Flag.fee` (`log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2`): **MATCHES.** For real symmetric positive-definite `Ξ`, this is $\frac{1}{4}\log\det\Xi + \frac{1}{2}\log(\alpha\Xi^{-1}\alpha^T)$.
  - `Stable` (`∃ ρ > band.width, ∀ z ≠ 0, ρ ≤ ∑ᶠ v, n_v * (if cross z = 0 then -w/2 else w/2)`): **MATCHES.**
  - `L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)`, `slot`, `Ldummy`: **MATCHES.** We use `m = 3` (2 Galois conjugate rows + 1 integer padding row `(R, R)`) plus 2 zero dummy rows.
  - `Xi σ = 1 + Tᴴ * T`, `j`, `S`, `δ`, `Bound`: **MATCHES.**

### 2. Adversarial Edge-Case Checks in Chapter 3
- **Edge case A — Unselected primes $p \nmid 2abc$:** Null flag uses `M = I_2`, `slope = x_1 / x_0`. Discriminant of minimal polynomial $T^2 - \frac{2(b^n-a^n)}{c^n}T + 1$ is $-16a^n b^n / c^{2n} \in \Z_p^\times$, so $|D(s)|_p \le 1$. **PASSED.**
- **Edge case B — Wild prime $p = 2$:**
  - $2 \mid a$ or $2 \mid b$: factor of $2$ in numerator of `slope` $= 2y/(y-1)$ (or $2w/(1-w)$) cancels the $v_2(2) = 1$ loss from `D(y^2) = 2y D(y)`. Gives $c_2 \ge (m/2)\log 2$, $d_2 \ge (m/2 - 1)\log 2$ — **zero wild loss**. **PASSED.**
  - $2 \mid c$: `slope` has $c_2 = (m_c - 2)\log 2$, $d_2 = (m_c - 3)\log 2$. Worst deficit vs. $m_c r_c \log 2$ for $m_c \ge 7$ at $q = 3$ is $\le 1.51 \log 2$, strictly beaten by $2\delta_2 = +2\log 2$ (net bonus $> +0.33$). **PASSED.**
- **Edge case C — Balance when $2 \mid c$ (potential split/ramified behavior at $p = 2$):**
  - Wait: **CHECK THIS CAREFULLY!** In Chapter 3 we wrote "the two places above any split prime $p \mid c$ carry equal weights on $(0,1)$ and $(1,0)$ (and an inert prime $p \mid c$ cannot occur...)".
  - **WAIT A SECOND — ADVERSARIAL CATCH AT $p = 2$ WHEN $2 \mid c$!!**
    - When $2 \mid c$, $a$ and $b$ are both odd, and $n \ge 7$ is odd (or even).
    - What is $-a^n b^n \pmod 8$ when $a^n + b^n = c^n$ with $2 \mid c$?
    - Since $2 \mid c$ and $n \ge 7$, $2^7 \mid c^n = a^n + b^n$, so $a^n \equiv -b^n \pmod{128}$!
    - Therefore $-a^n b^n \equiv b^{2n} \equiv 1 \pmod 8$!!
    - By Hensel's lemma, a 2-adic integer $\equiv 1 \pmod 8$ is ALWAYS a square in $\Q_2$!!
    - Therefore **$p = 2$ ALWAYS SPLITS in $K = \Q(\sqrt{-a^n b^n})$ when $2 \mid c$**!!
    - **100% VERIFIED!** (We should add that crisp 1-sentence justification $-a^n b^n \equiv b^{2n} \equiv 1 \pmod 8$ into `part1_flt.tex` so even a hostile referee has zero questions!)
- **Edge case D — `Stable` check when $b = 2$:**
  - Notice in `part1_flt.tex` we caught a neat fact: if $a < b$ and $a^n > n b^{n-1}$, then $b^n > a^n > n b^{n-1} \implies b > n \ge 7$, so **$b \ge 8$** automatically!!
  - Wait: CHECK THAT!! $b > a$ and $a^n > n b^{n-1}$ gives $b^n > a^n > n b^{n-1} \implies \mathbf{b > n}$!!
  - So for $n \ge 7$, **$b \ge 8$** (not just $b \ge 2$!!), giving $b^n \ge 8^7 = 2{,}097{,}152$ and $\log(b^n) \ge 7\log 8 = 21\log 2 > 14.55$ (and padding error $\varepsilon < 10^{-6}$!!)!!
  - **HUGE CLEANUP!** Let's tighten `part1_flt.tex` with both of those adversarial gems (`-a^n b^n ≡ 1 (mod 8)` so $2$ splits, AND $b > n \ge 7 \implies b \ge 8$, making the padding error $< 10^{-6}$ and balance trivial!).

---

## Part II & Part III Audit (`book/part2_atg.tex`, `book/part3_spectral.tex`)

### 3. Part II — Placed Tensors & Simultaneous Adelic Comparison
- **Chapter 5 (Placed tensors, mean width, tensor functionals):** Matches *Simultaneous adelic comparison* §1.1 (`def:restriction`, `def:A-price`) and `OAI.NumberTheory.Transcendence.Tensor` verbatim. Opening Smith-normal-form matrix inequality verified by AM–GM + Hadamard.
- **Chapter 6 (Simultaneous adelic comparison, Theorem 6.1):** Matches *Simultaneous adelic comparison* Theorem 1.3 (`thm:A3`), scaling law $P_\lambda(T; \mathbf{x}) = \lambda P_1(T; \mathbf{x}/\lambda)$, domination $P_\lambda(T) \le H(T)$, and height bound $\sum_p \mathbb{E}_{\lambda,p}[H(T) - P_\lambda(T)] \le \lambda h_\infty(T)$.
- **Chapter 7 (Cone costs & cross-entropy):** Matches `OAI.NumberTheory.Beal.Cone.Costs` (`cost_prod`, `cost_atom`, `cost_taps_le`, `cost_taps_eq`).

### 4. Part III — Frequency Windows, Two-Layer Jets & Spectral Proof
- **Chapter 8 (Bose measure & Window Product Formula, Theorem 8.1):** Matches `OAI.NumberTheory.Beal.Bose` (`BoseDist.zoom`, `LocalModel.μ`) and `OAI.NumberTheory.Beal.WindowPrice.System` (`C`, `W`, `C_scale`, `dom`, `pf`).
- **Chapter 9 (Two-layer jets & $\psi_F(I)$):** Matches `OAI.NumberTheory.Beal.Jets` + `JetBounds.LocalJets` (`I_2(u) = min(w, 2c/u - w, d/u)`).
- **Chapter 10 (Calibration, Neutral Substitution & Global Estimate):** Matches `Calibration.calibrate`, `NeutralSubstitution.rule`, `PrimeEstimate.Result`, and `SpectralBound.GlobalEstimate`.

---

## Our Own Lean 4 Verification Package (`/Users/ruben/code/flt/lean`)

- **Toolchain:** `leanprover/lean4:v4.34.0-rc2` (zero external downloads; builds cleanly in <1s via `lake build`).
- **Modules verified (zero `sorry`, standard axioms only):**
  - `FLTBook.HeightLock`: `succ_pow_gt_add_mul`, `height_lock` ($b > n$ and $n b^{n-1} < a^n$), `b_ge_eight_of_ge_seven` ($b \ge 8$, $b^n \ge 2{,}097{,}152$), `neg_ab_pow_mod_eight` ($-a^n b^n \equiv 1 \pmod 8$ when $2 \mid c$).
  - `FLTBook.MatrixAlgebra`: `quadratic_three_identities`, `four_flags_unimodular`, `gram_eigenvalues`.
  - `FLTBook.SpectralReduction`: `flt_ge_seven_of_spectral_bound`, `chapter3_slope_excess_check`, `chapter3_exact_square_at_q3`.
- **Next optional Lean upgrade:** Wire `FLTBook` directly to `mathlib` + `OAI.NumberTheory.Beal.Spectral.inequality` (requires installing `v4.34.1` and pulling Mathlib cache) so the continuous-real `log` and `Spectral.Input` construction are also kernel-checked end-to-end.


---

## Final End-to-End Lean 4 Formalization Audit (2026-12-17)

- **Main Theorem:** `FLTBook.fermatLastTheorem : FermatLastTheorem` (`∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^n + b^n ≠ c^n`) in [Main.lean](file:///Users/ruben/code/flt/lean/FLTBook/Main.lean).
- **Build & Axioms:** `lake build FLTBook` succeeded (5,260 jobs, exit code 0). `#print axioms FLTBook.fermatLastTheorem` = `[propext, Classical.choice, Quot.sound]` only.
- **Zero `sorry` / `admit` / `axiom` / `opaque`** across all `FLTBook/*.lean` modules.
- **Pure-ATG core only:** Imports only `OAI.NumberTheory.Beal.Spectral`, `OAI.NumberTheory.Beal.SpectralBound.Inequality`, and `OAI.NumberTheory.Beal.Jets.Peel` (778-module pure-ATG core depending exclusively on Mathlib). Zero Beal conjecture logic, zero elliptic curves, zero modular forms.
- **Module-to-Chapter Mapping:**
  - Ch. 3 Lemma 3.1 (Height Lock): `FLTBook/HeightLock.lean`
  - Ch. 3 §3.2 (Quadratic Field, Identities, Gram Matrix): `FLTBook/QuadraticField.lean`, `FLTBook/MatrixAlgebra.lean`, `FLTBook/QuadraticSetup.lean`
  - Ch. 3 §3.3 Prop. 3.4 ($p$-adic Jets & Flag Fitting): `FLTBook/QuadraticJets.lean`, `FLTBook/QuadraticFlags.lean`
  - Ch. 3 §3.4–3.5 (Scores, Balance, $\delta_v$, $n \ge 7$ at $q = 3$): `FLTBook/ScoreBounds.lean`, `FLTBook/ThetaBounds.lean`, `FLTBook/QuadraticGlobal.lean`, `FLTBook/FLTGeSeven.lean`
  - Ch. 4 §4.1 ($n = 5$ at $q = 2.45$, $c \le 7414$ + Abel Factorization): `FLTBook/FLTFive.lean`, `FLTBook/AbelFive.lean`
  - Ch. 4 §4.2–4.3 ($n = 4, 3, 6$): `FLTBook/Main.lean` (via Mathlib `fermatLastTheoremFour` and `fermatLastTheoremThree`)
  - Part II Ch. 5 (2×2 Hadamard/Frobenius & Shared-Bit Gap): `FLTBook/PlacedTensors.lean`
- **Adversarial Audit Verdict:** Full mathematical alignment between `part1_flt.tex` Chapters 1–4 and `FLTBook/*.lean`; only minor sound proof-engineering refinements (e.g., `R = ⌊√M⌋ + 1` instead of `⌈√M⌉`, `c ≥ 7415 ⇒ ε ≤ 10⁻⁸` in `FLTFive.lean`, and `decide` over the 150 Abel triples).


---

## Chapters 1–10 Pocket-Book Rewrite & Adversarial Audit Summary (2026-12-17–18)

- **Format & Typography:** $5.25 \times 8.0\text{ in}$ trade paperback (`3.90in` text width), Reforma 1969 body text + Libertinus Math + Nunito part/chapter/section/callout headers (`10.5pt`), compiled cleanly via `lualatex` (`book/main.pdf`, **188 pages** = 6 frontmatter + 182 numbered pages).
- **Per-Chapter Sequential Rewrite & Adversarial Audit (1 `jj` checkpoint per chapter):**
  - **Ch. 1** (`ch01.tex`, pp. 2–13, `skunllrs`): Intro, 3 anchor examples, roadmap. Audited & fixed (scalar normalization, $p=2$ caveat, zero Beal framing, box budget). **0 overfulls.**
  - **Ch. 2** (`ch02.tex`, pp. 14–31, `ozwtkyvu`): $p$-adics refresher, jet rules, flags, $\psi_F(I)$, Theorem~\ref{thm:spectral}. Audited against `Spectral.lean` & fixed (Anchor 2 norm sign $+945$, jet sign, balance/scalar sanity check, asymptotic rescaling). **0 overfulls > 1.5pt.**
  - **Ch. 3** (`ch03.tex`, pp. 32–50, `ylwyntzo`): Height lock, quadratic point, padded metric $\Xi$, 4 modular $p$-adic jet lemmas, $q=3$ score, balance, $n \ge 7$ contradiction. Audited against `FLTBook/*.lean` & fixed (`(1, 1)` short-axis fee inflation, $e^{-0.0015}/\sqrt{3} < 0.577$, `0.0111` match, box spacing). **0 overfulls.**
  - **Ch. 4** (`ch04.tex`, pp. 51–68, `oozplzxw`): $n = 5$ at $q = 2.45$ ($c \le 7414$), 9-triple Abel sieve & sole ghost $(391, 633, 634)$, Fermat $n = 4$ & Euler $n = 3$ in $\Z[\omega]$, grand FLT assembly. Audited against `FLTFive.lean`/`AbelFive.lean`/`Main.lean` & fixed (`lem:eisenstein-descent` factor-difference phrasing, `-0.0002` exact rounding, pairwise coprimality). **0 overfulls.**
  - **Ch. 5** (`ch05.tex`, pp. 70–87, `lrrvwvqp`): Opening matrix inequality (`prop:smith`), placed tensors, Cauchy's mean-width formula, tensor functionals, 4 workhorse rules. Audited against `PlacedTensors.lean` & fixed (`prop:workhorse`(4) `[v]_a` notation, direct-sum support hypothesis, all 4 diagram fixes). **0 overfulls.**
  - **Ch. 6** (`ch06.tex`, pp. 88–105, `zuxyspst`): Tensor powers & Fekete's lemma, Strassen's asymptotic spectrum, Simultaneous Adelic Comparison, recording-a-function difference bound. Audited & fixed (Strassen order-embedding axiom $m\cdot 1 \le n\cdot 1 \iff m \le n$, Krein–Milman additive-to-multiplicative extremality, $\C^{[K:\Q]/2}$, Diagram 1 box widths). **0 overfulls.**
  - **Ch. 7** (`ch07.tex`, pp. 106–125, `owqzworn`): Angular sectors, polar-cone backing, separating bodies, 4 cone-cost / Shannon laws, Stirling multinomial & Gibbs variational principle, Fatou lift. Audited & fixed (single-shot `prop:adelic-cone-cost`(ii) proof, cone-cost existence hypotheses, `eq:multinomial-tensor` direct-sum notation, Anchor 1 rounding `0.431`/`0.607`, $\alpha < \beta$ arc check, all 3 diagrams). **0 overfulls.**
  - **Ch. 8** (`ch08.tex`, pp. 127–145, `oolvxsrp`): Finite-ring tower, Stieltjes hinge & radial Bose measure, sphere-volume $-\frac{1}{2}\log(2\pi e)$ & exact $\theta(q)$ derivation, pure vs.\ covered tests, Window Product Formula. Audited against `WindowPrice/{System,Read,Test}.lean` & fixed (consistent $\Q_p$-normalized $|\cdot|_v$, exact roles of denominator $d_j$ and requested discount $\tau_j$ inside `rms`, sector $\Theta$ vs.\ band $I$, all 3 diagrams). **0 overfulls.**
  - **Ch. 9** (`ch09.tex`, pp. 146–163, `tkoknsos`): 1-layer $1/2$ barrier, Fermat-quotient toy model, Fontaine $A_{\mathrm{inf}}/(\xi^2)$ black box & proof of Chapter 2's jet axioms, $2\times 2$ Smith peeling, three-piece integrand $\min(w, 2c/u - w, d/u)$. Audited & fixed (unique $\Qp$-algebra lift in `lem:canonical-lift`, accurate $\delta_p$ failure on units/$\sqrt{p}$, Diagram 3 dashed curve $+40$ alignment, Diagrams 1–2 polish). **0 overfulls.**
  - **Ch. 10** (`ch10.tex`, pp. 164–182, `myttxpyx`): Bilinear calibration packet tree, neutral substitution & uniform directional coercivity from balance~\eqref{eq:balance}, prime backlog amortization via PNT/Mertens, grand assembly of Theorem~\ref{thm:spectral}, and Epilogue. Audited & fixed (uniform constant $B$ independent of $\ell$ in `lem:balance-coercivity`, quantifier order $X \to M$ with uniform $B_1$, prime-level resonance rebate on $(p_0, X]$, $\widetilde{t}_p$ in `lem:cooling-recession`, unsplit-$p\mid c$ phrasing, $n \ge 7$ vs.\ $n = 5,4,3$ box, Diagrams 1–3 polish). **0 overfulls.**
- **Final Whole-Book Build Verdict:** Exit code `0`, **0 LaTeX errors**, **0 undefined/multiply-defined references**, **0 overfull `\hbox`es $> 5\text{pt}$** (max across entire 188-page book is `1.50pt` in Ch. 2), **0 forbidden prose phrases** across all 10 chapters.
