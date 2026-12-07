# Formalization of *Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon their fateful encounter* (`arXiv:2408.06797v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Bayesian probability models, self-locating and outsider conditional
updates, multi-day and multi-lab generalizations, and literature comparisons in Laurens Walleghem's
preprint `arXiv:2408.06797v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Laurens
Walleghem, *"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon their
fateful encounter"* (`arXiv:2408.06797v1`, submitted 2024-08-13).

### 1. Section 5, Footnote 9 (`main.tex`, line 509, `arXiv:2408.06797v1`)

* **Compiled source claim**: Considering the `N`-day fair-coin extension of the Sleeping Beauty
  protocol in which Sleeping Beauty is awakened on `N` consecutive days under Tails and on a single
  day under Heads (each awakening lasting `z ∈ (0, 24)` hours), Footnote 9 writes:
  *"Using the same calculus as above in Section 2, Beauty has credence `1/N` in Heads, whereas
  Prince Probability has credence `1/2` in Heads. Taking `N → ∞` Beauty now has credence `0` in
  Heads, whereas Prince Probability has non-zero credence `1/2` in Heads."* (The preceding sentence
  in the same footnote also writes *"compared to one single day for Tails"* where *"Heads"* is
  intended.)
* **Mathematical note**: Under the Section 2 calculus (explicitly derived earlier in Section 2,
  Equation (6), `main.tex:214`; see also Remark 1), Sleeping Beauty is awakened `1` time under
  Heads and `N` times under Tails with equal prior coin probabilities `1 / 2`, so her posterior
  credence in Heads when awake is `1 / (N + 1)` rather than `1 / N`. For every integer `N ≥ 1`,
  `1 / (N + 1) ≠ 1 / N` (for example, in the canonical `N = 2`, `z = 1` protocol of Section 2, the
  posterior is `1 / 3 ≠ 1 / 2`). Because `1 / (N + 1) → 0` as `N → ∞`, the asymptotic conclusion
  of Footnote 9—that Sleeping Beauty's posterior credence in Heads tends to `0` while Prince
  Probability's unconditioned prior remains `1 / 2`—holds without change.
* **Lean counterexample on the canonical protocol measure**:
  * `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_real_sbHeadsEvent_ne_one_div`
    (`Papers/arxiv_2408_06797/ContinuousProtocol.lean`): proves that on the Borel product measure
    `continuousSBMeasure (1 / 2) N` on `Bool × ℝ`, for every `N > 0` and `z ∈ (0, 24)`,
    `((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N z]).real sbHeadsEvent ≠ 1 / (N : ℝ)`.
  * `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_two_one_ne_half`
    (`Papers/arxiv_2408_06797/ContinuousProtocol.lean`): specializes this to the canonical 2-day,
    1-hour experiment (`N = 2`, `z = 1`), showing `1 / 3 ≠ 1 / 2`.
* **Sharp formalized statements**:
  * `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_real_sbHeadsEvent`
    (`Papers/arxiv_2408_06797/ContinuousProtocol.lean`): proves the exact finite-`N` formula
    `((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N z]).real sbHeadsEvent = 1 / ((N : ℝ) + 1)`.
  * `Papers.arxiv_2408_06797.tendsto_cond_sbAwakeEvent_half_real_sbHeadsEvent_atTop`
    (`Papers/arxiv_2408_06797/ContinuousProtocol.lean`) and
    `Papers.arxiv_2408_06797.continuousSB_half_prior_and_tendsto_awake_posterior`
    (`Papers/arxiv_2408_06797/CenteredWorlds.lean`): prove that as `N → ∞`, Sleeping Beauty's
    awake posterior credence in Heads converges to `0` while Prince Probability's prior credence in
    Heads equals `1 / 2` for every `N ≥ 1`.

## Source & Attribution

* **Title**: *Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon their fateful encounter*
* **Author**: Laurens Walleghem (Department of Mathematics, University of York; International Iberian Nanotechnology Laboratory)
* **Copyright**: Copyright © 2024 Laurens Walleghem, retained under the Creative Commons Attribution 4.0 International License.
* **Source**: https://arxiv.org/abs/2408.06797 (`arXiv:2408.06797v1`, `math.PR`, submitted 2024-08-13)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv-2408.06797.lean` and `Papers/arxiv-2408.06797/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2408.06797v1`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

* **Formalized content**: Covers every quantitative probability space, numbered equation
  (Equations (1)–(21)), multi-day generalization (Section 2, Remark 1), dreaming/asleep credence
  calculation, `M`-lab copy-Sleeping-Beauty protocol and unfair-coin analysis (Section 3 and
  Footnote 6), Elga's centered-world Principle of Indifference derivation, Lewis's Halfer Monday
  update, White's generalized random waking-device model, Dorr–Arntzenius four-event elimination,
  Groisman's repeated-run strong-law limit (Section 4), and the pre-meeting divergence,
  upon-meeting agreement, and `N → ∞` limit analysis (Section 5 and Footnote 9).
* **Narrative sections**: Qualitative philosophical discussions in Sections 4 through 6 (such as
  conceptual remarks on Boltzmann Brains, Dutch Book literature pointers, and quantum
  Frauchiger–Renner interpretations beyond the probabilistic prior/posterior comparisons formalized
  here) do not state additional mathematical theorems in `arXiv:2408.06797v1`.

## Module Structure & Source Correspondence

| Module | Source sections (`arXiv:2408.06797v1`) | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_06797/ContinuousProtocol.lean` | Section 2 ("A Thirder's Tale of Beauty and the Prince", Eqs. (1)–(4), Remark 1, Eqs. (5)–(9)), Section 3.2 (`main.tex:389`), Section 4.1 (Eq. (20)), Section 5 (Footnote 9) | Borel product measure `continuousSBMeasure h N` on `Bool × ℝ` over `[0, 24 * N)`, awake posteriors `1 / (N * ((1 - h) / h) + 1)` and `1 / (N + 1)` (`1 / 3` for `N = 2, h = 1 / 2`; `1 / 10` for `N = 9`; `1 / 7` for `N = 2, h = 1 / 4`), duration independence in `(0, 24)`, dreaming/asleep posterior `(1 - x / 48) / (2 - 3 * (x / 48)) > 1 / 2` (with `x = 23` and `x = 1` evaluations `25 / 27` and `47 / 93`), and the `N → ∞` limit `0`. |
| `Papers/arxiv_2408_06797/CopyProtocol.lean` | Section 3 ("Variations of the Sleeping Beauty problem"), Section 3.1 ("The copy Sleeping Beauty version", Eqs. (10)–(16), `main.tex:328–331`), Section 3.2 ("Sleeping Beauty and an unfair coin toss", Footnote 6, Eqs. (17)–(19)) | `M`-lab copy-Sleeping-Beauty measure `copySBMeasure M h` on `Bool × Finset (Fin M) × Fin M`, Prince Probability's posterior `h / (h + 2 * (1 - h))` upon finding Beauty (`1 / 3` for `h = 1 / 2`, `1 / 7` for `h = 1 / 4`, independent of `M ≥ 2`), empty-lab posterior (`1` for `M = 2`, `(M - 1) / (2 * M - 3) ∈ (1 / 2, 1)` strictly decreasing in `M` for `M > 2`), single-lab conditioning, and invariance under Prince Probability's visit. |
| `Papers/arxiv_2408_06797/CenteredWorlds.lean` | Sections 3.1, 3.2, Section 4.1 ("Elga's argument for 1/3 and the Principle of Indifference", Eq. (20)), Section 4.2 (`main.tex:468, 486`), Section 5 ("The Sleeping Beauty problem and the Frauchiger--Renner paradox", `main.tex:509–512`) | Cross-protocol equality between `copySBMeasure` and 2-day `continuousSBMeasure`, pre-meeting divergence versus upon-meeting agreement, Elga's centered-world theorem on `Measure (Bool × Fin N)` with concrete pushforward instantiation `continuousAwakeCenteredMeasure`, Lewis's Halfer `2 / 3` Monday update, and Dorr–Arntzenius `1 / 3` elimination on `uniformOn Set.univ`. |
| `Papers/arxiv_2408_06797/RandomWaking.lean` | Section 4.2 ("The Thirders vs. the Halfers", `main.tex:472–491`, Eq. (21)) | White's random waking-device measure `whiteSBMeasure c` on `Bool × Bool × Bool × ℝ` proving `P(H \| W) = 1 / (3 - c) → 1 / 2` as `c → 1` while `P(H \| awake now) = 1 / 3` for all `c ∈ (0, 1]`, plus Groisman's strong-law almost-sure convergence of the Heads note fraction on `ℕ → Bool` to `1 / (N * ((1 - h) / h) + 1)` (`1 / 3` for `N = 2, h = 1 / 2`). |
| `Papers/arxiv-2408.06797.lean` | Full paper (`arXiv:2408.06797v1`) | Top-level umbrella re-exporting all four modules. |
