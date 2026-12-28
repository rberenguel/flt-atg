# Fermat's Last Theorem via Arithmetic Tensor Geometry

> [!NOTE]
> **Work in Progress:** The book exposition (`book/`) is an active draft and still needs a full end-to-end prose and mathematical review. Expect edits, clarifications, and typographic polish.

A self-contained, modularity-free book exposition and machine-checked Lean 4 proof of **Fermat's Last Theorem** for all $n \ge 3$—with zero elliptic curves, zero modular forms, and zero computer search.

Building on the *Arithmetic Tensor Geometry* (ATG) formalism released by OpenAI in December 2026, this repository pairs a readable 10-chapter pocket book with a standalone Lean 4 formalization of the exact route presented in the text.

---

## What's Inside

- **[`book/`](book/)** — A ~200-page XeLaTeX book (*Fermat's Last Theorem via Arithmetic Tensor Geometry: A Self-Contained, Modularity-Free Exposition*), compiled as [`book/main.pdf`](book/main.pdf). Written for readers with undergraduate linear algebra, multivariable calculus, and first-course algebra—no elliptic curves, Galois representations, or $p$-adic Hodge theory required.
- **[`lean/`](lean/)** — A Lean 4 (`v4.34.1`) formalization (`FLTBook` + the vendored `OAI` ATG library) proving Mathlib's exact `FermatLastTheorem` statement (`FLTBook.fermatLastTheorem`) under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

---

## The Proof at a Glance

Instead of attaching an elliptic curve to a hypothetical solution $a^n + b^n = c^n$, the book works *punchline first* using one explicit **balanced spectral height inequality** on $\mathbb{P}^1$ (Theorem 2.6):

| Part | Chapters | What Happens |
| :--- | :--- | :--- |
| **Front Matter** | *How to Read This Book* | Prerequisites, reading tracks (70-page short flight vs. full 195-page trail), and the three recurring pocket anchors. |
| **Part I: The Punchline** | **Ch. 1–4** | Refreshes $p$-adics and states Theorem 2.6; plugs in the single imaginary quadratic point $K = \mathbb{Q}(\sqrt{-a^n b^n})$ on the band $[1, 3)$ to settle all $n \ge 7$ in a few pages; uses the same bound at $q = 2.45$ ($c \le 7414$) + Abel's factorization for $n = 5$, and classical descents for $n = 4, 3$. |
| **Part II: Placed Tensors** | **Ch. 5–7** | Proves the $2 \times 2$ Smith matrix inequality, defines placed tensors in $\mathbb{R}^2$ and Cauchy's half-perimeter mean width, introduces Strassen's asymptotic spectrum and Simultaneous Adelic Comparison, and derives Shannon entropy as cone cost in an angular sector. |
| **Part III: Spectral Inequality** | **Ch. 8–10** | Breaks three walls: continuous frequency windows and the Window Product Formula (Ch. 8), two-layer $p$-adic jets via arithmetic dual numbers $A_2$ (Ch. 9), and bilinear calibration + neutral substitution + prime averaging (Ch. 10) to complete the proof of Theorem 2.6. |
| **Back Matter** | *Afterword* | Perspective on the proof, quick-reference index of the three anchors and five clearly marked black boxes, and further reading. |

---

## Repository Structure

```text
.
├── book/
│   ├── main.tex              # Master XeLaTeX book (5.25" x 8.0" pocket format)
│   ├── main.pdf              # Pre-built PDF
│   ├── STYLE_GUIDE.md        # Editorial and typographic conventions
│   └── chapters/             # front_howto, ch01–ch10, back_afterword
└── lean/
    ├── lean-toolchain        # leanprover/lean4:v4.34.1
    ├── lakefile.toml         # Lake project config (depends on mathlib)
    ├── FLTBook.lean          # Root library import
    ├── FLTBook/              # Standalone proof matching Chapters 1–4
    │   ├── HeightLock.lean
    │   ├── MatrixAlgebra.lean
    │   ├── SpectralReduction.lean
    │   ├── PlacedTensors.lean
    │   ├── QuadraticField.lean
    │   ├── ScoreBounds.lean
    │   ├── QuadraticJets.lean
    │   ├── QuadraticSetup.lean
    │   ├── QuadraticFlags.lean
    │   ├── QuadraticGlobal.lean
    │   ├── ThetaBounds.lean
    │   ├── AbelFive.lean
    │   ├── FLTGeSeven.lean   # All n >= 7 via K = Q(sqrt(-a^n b^n)) on [1, 3)
    │   ├── FLTFive.lean      # n = 5 via q = 2.45 (c <= 7414) + Abel's sieve
    │   └── Main.lean         # FLTBook.fermatLastTheorem : FermatLastTheorem
    └── OAI/                  # Vendored ATG formalism (underlying spectral inequality)
```

---

## Building the Book

The pre-built PDF is checked in at [`book/main.pdf`](book/main.pdf). To rebuild from source with XeLaTeX:

```sh
cd book
xelatex main.tex
xelatex main.tex
```

> **Fonts:** `book/main.tex` uses `Reforma 1969` (body), `Nunito` (headings), and `Libertinus Math` (math). If those system fonts aren't installed, swap `\setmainfont` / `\newfontfamily\nunitofont` in `book/main.tex` for any installed serif/sans pair (e.g. `Libertinus Serif` / `Inter`).

---

## Verifying the Lean 4 Formalization

Requires [elan](https://github.com/leanprover/elan) (`leanprover/lean4:v4.34.1`):

```sh
cd lean
lake exe cache get   # fetch pre-built Mathlib oleans
lake build
```

The final theorem in [`lean/FLTBook/Main.lean`](lean/FLTBook/Main.lean) is:

```lean
theorem FLTBook.fermatLastTheorem : FermatLastTheorem
```

which proves Mathlib's `∀ n ≥ 3, FermatLastTheoremFor n` with no extra axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

---

## License & Attribution

This repository is licensed under the **[Apache License 2.0](LICENSE)** (matching both `openai/math` and `mathlib4`). See [`NOTICE`](NOTICE) for full third-party notices.

- **Book & standalone Lean proof (`book/`, `lean/FLTBook/`):** Ruben Berenguel with Gemini Neon (December 2026).
- **Arithmetic Tensor Geometry formalism & vendored Lean library (`lean/OAI/`):** Built on the OpenAI Math Release ([`github.com/openai/math`](https://github.com/openai/math), Apache License 2.0), specifically:
  - OpenAI, *Arithmetic tensor geometry* (December 11, 2026 edition)
  - OpenAI, *Adelic comparison for tensors and Hodge filtrations* (December 11, 2026 edition)
- **Mathlib4:** Uses [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) (Apache License 2.0) for the `FermatLastTheorem` statement and classical $n = 3, 4$ proofs.
