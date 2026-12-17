# Book Style Guide — "Math Nice, Not Math Kill"

Target reader: a former mathematician reading at the airport or the beach.

## Prerequisite Baseline
- **Assume undergraduate math only:** linear algebra, calculus, and basic rings/fields.
- **Never drop grad-school objects cold:** $p$-adic numbers ($\mathbb{Q}_p, \overline{\mathbb{Q}}_p, \mathbb{C}_p$), completions, number fields, rings of integers, and places are *not* assumed — always introduce them with a crisp, self-contained reminder and concrete intuition before using them.
- **Avoid dismissive jargon & unexplained shorthand:** Never write "completely elementary" or "trivial"; avoid unexplained superscript shorthand like $\mathbb{Q}^\times$ or $\mathbb{Z}_p^\times$ (write $\mathbb{Q} \setminus \{0\}$ or "$p$-adic unit, meaning $|u|_p = 1$").

## Voice & Prose (Seven Core Rules)
1. **Tone:** Write in an engaging, clear lecture-hall voice (think Ravi Vakil or John Stillwell, not Bourbaki). Use active voice and "we."
2. **Motivate First:** Never introduce a definition without first explaining the problem or obstruction that makes it necessary.
3. **Chunk Proofs:** Keep individual proofs under ~450 words. Break longer arguments into named Lemmas. Start any proof over 10 lines with a 2-sentence informal "Game Plan."
4. **Signpost Intent:** Explain why a step or auxiliary object is being introduced before writing the algebra. Never use "clearly," "obviously," or "trivially"—give a 3-word reason instead.
5. **Anchor Examples:** Revisit the same 2–3 concrete examples throughout the book whenever a new abstract concept is introduced:
   - The $2 \times 2$ diagonal matrix $\operatorname{diag}(1, p^m)$ (our prototype for $p$-adic rank drop, placed tensors, and Smith comparison).
   - The quadratic point $x = (\sqrt{-a^n b^n} - b^n, \sqrt{-a^n b^n} + b^n)$ (illustrated on concrete small triples like $a=2, b=3$ for intuition).
   - A two-point wire $D_{\{x,y\}}(q)$ and its planar mean width (our geometric prototype for moving legs and convex hulls).
6. **Black-Box Detours:** If a required theorem from another field is too heavy to prove cleanly, state it as a black box, give a heuristic or toy example for why it's true, and keep moving.
7. **Notation Hygiene:** Introduce symbols only when needed, and briefly remind the reader of any notation that hasn't been used in the last chapter.

## Lean-to-Prose Hygiene
- **Preserve logical equivalence, not Lean's proof structure:** Every theorem statement and mathematical step stays adversarially verified against our compiling Lean 4 formalization (`book/audit_notes.md`), but **never** mirror Lean's mechanical helper lemmas, type coercions, or bookkeeping splits 1-to-1 in the prose. Absorb pure bookkeeping into natural prose, and keep the Lean module/theorem mapping in LaTeX comments or an appendix.

## Visual Signposts (Callout Boxes)
- **Strict budget:** At most **one callout box every 2–3 pages**, and **never two boxes back-to-back** (avoid noisy textbook fatigue).
- Available box styles:
  - **`eyeon` ("Keep your eye on this"):** Highlights the single key mechanism or inequality that will do the heavy lifting later.
  - **`bigpicture` ("Why this matters"):** Explains the conceptual payoff or how a lemma connects to the main FLT contradiction.
  - **`intuition` ("The intuition"):** Gives the geometric, physical, or information-theoretic picture behind a technical definition.

## Print & Page Layout
- **Trim size:** $5.25 \times 8.0\text{ in}$ ($133 \times 203\text{ mm}$) — classic trade paperback, slightly smaller than Springer, comfortable for pocket/beach reading and standard POD (KDP / IngramSpark).
- **Margins & typography:** `10.5pt` **Reforma 1969** (`Blanca`/`Negra` + italics via `lualatex` + `fontspec`, leading `1.08`) for body text, **Libertinus Math** (`Scale=MatchLowercase` via `unicode-math`) for math, and **Nunito** (`Regular`/`Bold`) for part/chapter/section headings, running headers, and callout box titles; `twoside`, `openany`, inner binding margin `0.75in`, outer `0.60in`, top `0.72in`, bottom `0.78in`.
- **Narrow-column display math ($3.90\text{ in}$ text width):** Break any display equation longer than ~45 characters using `multline` or `align`, and introduce local shorthand (e.g., "set $\Delta = \dots$") rather than carrying wide expressions across multiple lines. Zero overfull `\hbox` overflows allowed on display equations.
