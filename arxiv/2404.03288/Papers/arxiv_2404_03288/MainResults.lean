module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Sac-Épée, "Small degree Salem
   numbers with trace -3", arXiv:2404.03288, https://arxiv.org/abs/2404.03288. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03288.Theory
public import Papers.arxiv_2404_03288.TablesDeg17to19
public import Papers.arxiv_2404_03288.TableDeg20Part1
public import Papers.arxiv_2404_03288.TableDeg20Part2

import Mathlib.Data.Finset.Card

/-!
# Main Results: Small Degree Salem Numbers with Trace `-3`

Top-level synthesis of all theoretical and computational results from Jean-Marc Sac-Épée,
*"Small degree Salem numbers with trace $-3$"* (`arXiv:2404.03288`), under standard Lean axioms.

## Main declarations

- Indexed table families and `_def` expansions:
  `deg17QPoly`/`deg17PPoly`/`deg17Approx` (`2` rows),
  `deg18QPoly`/`deg18PPoly`/`deg18Approx` (`4` rows),
  `deg19QPoly`/`deg19PPoly`/`deg19Approx` (`14` rows),
  `deg20QPoly`/`deg20PPoly`/`deg20Approx` (`45` rows).
- Certified pairwise-distinct table results:
  `table_deg34_salem_results`, `table_deg36_salem_results`,
  `table_deg38_salem_results`, `table_deg40_salem_results`.
- Unconditional `Finset ℝ` cardinality theorems:
  `exists_deg34_salem_finset` (`2`), `exists_deg36_salem_finset` (`4`),
  `exists_deg38_salem_finset` (`14`), `exists_deg40_salem_finset` (`45`),
  `exists_all65_salem_finset` (`65`).
- `table1_flammang_bounds`: unconditional Table 1 root-interval summary for `d = 17, 18, 19, 20`.
- `paper_unconditional_summary`: full unconditional synthesis combining Section 1 examples,
  Section 2.1 forward/converse correspondence, Section 2.2 Table 1 root-interval bounds,
  Smyth bound, and alternating-sign linear feasibility, and all 65 certified Salem numbers across
  degrees `34, 36, 38, 40`.

## Source correspondence

Synthesizes Sections 1–3 and Tables 1–7 of `main.tex`
(`arXiv:2404.03288`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03288

open Polynomial Real

section TableFamilies

/-- Table family of the `2` certified degree-`17` totally positive polynomials. -/
noncomputable def deg17QPoly (i : Fin 2) : ℤ[X] :=
  ([intListToPoly deg17Row1QCoeffs, intListToPoly deg17Row2QCoeffs]).getD i.val 0

/-- Definitional expansion of `deg17QPoly`. -/
theorem deg17QPoly_def :
    deg17QPoly = fun i : Fin 2 ↦
      ([intListToPoly deg17Row1QCoeffs, intListToPoly deg17Row2QCoeffs]).getD i.val 0 := by rfl

/-- Table family of the `2` certified degree-`34` trace-`-3` Salem polynomials. -/
noncomputable def deg17PPoly (i : Fin 2) : ℤ[X] :=
  ([intListToPoly (selfRecipFromDescHalf deg17Row1PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg17Row2PHalfCoeffs)]).getD i.val 0

/-- Definitional expansion of `deg17PPoly`. -/
theorem deg17PPoly_def :
    deg17PPoly = fun i : Fin 2 ↦
      ([intListToPoly (selfRecipFromDescHalf deg17Row1PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg17Row2PHalfCoeffs)]).getD i.val 0 := by rfl

/-- Table approximations for the `2` certified degree-`34` Salem numbers. -/
noncomputable def deg17Approx (i : Fin 2) : ℝ :=
  ([(2.9718375039 : ℝ), (2.7616448085 : ℝ)]).getD i.val 0

/-- Definitional expansion of `deg17Approx`. -/
theorem deg17Approx_def :
    deg17Approx = fun i : Fin 2 ↦
      ([(2.9718375039 : ℝ), (2.7616448085 : ℝ)]).getD i.val 0 := by rfl

/-- Table family of the `4` certified degree-`18` totally positive polynomials. -/
noncomputable def deg18QPoly (i : Fin 4) : ℤ[X] :=
  ([intListToPoly deg18Row1QCoeffs, intListToPoly deg18Row2QCoeffs,
      intListToPoly deg18Row3QCoeffs, intListToPoly deg18Row4QCoeffs]).getD i.val 0

/-- Definitional expansion of `deg18QPoly`. -/
theorem deg18QPoly_def :
    deg18QPoly = fun i : Fin 4 ↦
      ([intListToPoly deg18Row1QCoeffs, intListToPoly deg18Row2QCoeffs,
        intListToPoly deg18Row3QCoeffs, intListToPoly deg18Row4QCoeffs]).getD i.val 0 := by rfl

/-- Table family of the `4` certified degree-`36` trace-`-3` Salem polynomials. -/
noncomputable def deg18PPoly (i : Fin 4) : ℤ[X] :=
  ([intListToPoly (selfRecipFromDescHalf deg18Row1PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg18Row2PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg18Row3PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg18Row4PHalfCoeffs)]).getD i.val 0

/-- Definitional expansion of `deg18PPoly`. -/
theorem deg18PPoly_def :
    deg18PPoly = fun i : Fin 4 ↦
      ([intListToPoly (selfRecipFromDescHalf deg18Row1PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg18Row2PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg18Row3PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg18Row4PHalfCoeffs)]).getD i.val 0 := by rfl

/-- Table approximations for the `4` certified degree-`36` Salem numbers. -/
noncomputable def deg18Approx (i : Fin 4) : ℝ :=
  ([(2.9585975515 : ℝ), (2.9778824718 : ℝ), (2.6852347917 : ℝ), (2.6779781031 : ℝ)]).getD i.val 0

/-- Definitional expansion of `deg18Approx`. -/
theorem deg18Approx_def :
    deg18Approx = fun i : Fin 4 ↦
      ([(2.9585975515 : ℝ), (2.9778824718 : ℝ), (2.6852347917 : ℝ),
        (2.6779781031 : ℝ)]).getD i.val 0 := by rfl

/-- Table family of the `14` certified degree-`19` totally positive polynomials. -/
noncomputable def deg19QPoly (i : Fin 14) : ℤ[X] :=
  ([intListToPoly deg19Row1QCoeffs, intListToPoly deg19Row2QCoeffs,
      intListToPoly deg19Row3QCoeffs, intListToPoly deg19Row4QCoeffs,
      intListToPoly deg19Row5QCoeffs, intListToPoly deg19Row6QCoeffs,
      intListToPoly deg19Row7QCoeffs, intListToPoly deg19Row8QCoeffs,
      intListToPoly deg19Row9QCoeffs, intListToPoly deg19Row10QCoeffs,
      intListToPoly deg19Row11QCoeffs, intListToPoly deg19Row12QCoeffs,
      intListToPoly deg19Row13QCoeffs, intListToPoly deg19Row14QCoeffs]).getD i.val 0

/-- Definitional expansion of `deg19QPoly`. -/
theorem deg19QPoly_def :
    deg19QPoly = fun i : Fin 14 ↦
      ([intListToPoly deg19Row1QCoeffs, intListToPoly deg19Row2QCoeffs,
        intListToPoly deg19Row3QCoeffs, intListToPoly deg19Row4QCoeffs,
        intListToPoly deg19Row5QCoeffs, intListToPoly deg19Row6QCoeffs,
        intListToPoly deg19Row7QCoeffs, intListToPoly deg19Row8QCoeffs,
        intListToPoly deg19Row9QCoeffs, intListToPoly deg19Row10QCoeffs,
        intListToPoly deg19Row11QCoeffs, intListToPoly deg19Row12QCoeffs,
        intListToPoly deg19Row13QCoeffs, intListToPoly deg19Row14QCoeffs]).getD i.val 0 := by rfl

/-- Table family of the `14` certified degree-`38` trace-`-3` Salem polynomials. -/
noncomputable def deg19PPoly (i : Fin 14) : ℤ[X] :=
  ([intListToPoly (selfRecipFromDescHalf deg19Row1PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row2PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row3PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row4PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row5PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row6PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row7PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row8PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row9PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row10PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row11PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row12PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row13PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg19Row14PHalfCoeffs)]).getD i.val 0

/-- Definitional expansion of `deg19PPoly`. -/
theorem deg19PPoly_def :
    deg19PPoly = fun i : Fin 14 ↦
      ([intListToPoly (selfRecipFromDescHalf deg19Row1PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row2PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row3PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row4PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row5PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row6PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row7PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row8PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row9PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row10PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row11PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row12PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row13PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg19Row14PHalfCoeffs)]).getD i.val 0 := by rfl

/-- Table approximations for the `14` certified degree-`38` Salem numbers. -/
noncomputable def deg19Approx (i : Fin 14) : ℝ :=
  ([(3.1314069583 : ℝ), (3.1753281563 : ℝ), (3.1837638764 : ℝ), (3.1073115409 : ℝ),
      (3.1627585984 : ℝ), (3.0026153431 : ℝ), (2.9830177489 : ℝ), (2.8626146783 : ℝ),
      (2.8769732691 : ℝ), (2.8963426610 : ℝ), (2.8205243729 : ℝ), (2.7432751935 : ℝ),
      (2.4399913855 : ℝ), (2.3319842011 : ℝ)]).getD i.val 0

/-- Definitional expansion of `deg19Approx`. -/
theorem deg19Approx_def :
    deg19Approx = fun i : Fin 14 ↦
      ([(3.1314069583 : ℝ), (3.1753281563 : ℝ), (3.1837638764 : ℝ), (3.1073115409 : ℝ),
        (3.1627585984 : ℝ), (3.0026153431 : ℝ), (2.9830177489 : ℝ), (2.8626146783 : ℝ),
        (2.8769732691 : ℝ), (2.8963426610 : ℝ), (2.8205243729 : ℝ), (2.7432751935 : ℝ),
        (2.4399913855 : ℝ), (2.3319842011 : ℝ)]).getD i.val 0 := by rfl

/-- Table family of the `45` certified degree-`20` totally positive polynomials. -/
noncomputable def deg20QPoly (i : Fin 45) : ℤ[X] :=
  ([intListToPoly deg20Row1QCoeffs, intListToPoly deg20Row2QCoeffs,
      intListToPoly deg20Row3QCoeffs, intListToPoly deg20Row4QCoeffs,
      intListToPoly deg20Row5QCoeffs, intListToPoly deg20Row6QCoeffs,
      intListToPoly deg20Row7QCoeffs, intListToPoly deg20Row8QCoeffs,
      intListToPoly deg20Row9QCoeffs, intListToPoly deg20Row10QCoeffs,
      intListToPoly deg20Row11QCoeffs, intListToPoly deg20Row12QCoeffs,
      intListToPoly deg20Row13QCoeffs, intListToPoly deg20Row14QCoeffs,
      intListToPoly deg20Row15QCoeffs, intListToPoly deg20Row16QCoeffs,
      intListToPoly deg20Row17QCoeffs, intListToPoly deg20Row18QCoeffs,
      intListToPoly deg20Row19QCoeffs, intListToPoly deg20Row20QCoeffs,
      intListToPoly deg20Row21QCoeffs, intListToPoly deg20Row22QCoeffs,
      intListToPoly deg20Row23QCoeffs, intListToPoly deg20Row24QCoeffs,
      intListToPoly deg20Row25QCoeffs, intListToPoly deg20Row26QCoeffs,
      intListToPoly deg20Row27QCoeffs, intListToPoly deg20Row28QCoeffs,
      intListToPoly deg20Row29QCoeffs, intListToPoly deg20Row30QCoeffs,
      intListToPoly deg20Row31QCoeffs, intListToPoly deg20Row32QCoeffs,
      intListToPoly deg20Row33QCoeffs, intListToPoly deg20Row34QCoeffs,
      intListToPoly deg20Row35QCoeffs, intListToPoly deg20Row36QCoeffs,
      intListToPoly deg20Row37QCoeffs, intListToPoly deg20Row38QCoeffs,
      intListToPoly deg20Row39QCoeffs, intListToPoly deg20Row40QCoeffs,
      intListToPoly deg20Row41QCoeffs, intListToPoly deg20Row42QCoeffs,
      intListToPoly deg20Row43QCoeffs, intListToPoly deg20Row44QCoeffs,
      intListToPoly deg20Row45QCoeffs]).getD i.val 0

/-- Definitional expansion of `deg20QPoly`. -/
theorem deg20QPoly_def :
    deg20QPoly = fun i : Fin 45 ↦
      ([intListToPoly deg20Row1QCoeffs, intListToPoly deg20Row2QCoeffs,
        intListToPoly deg20Row3QCoeffs, intListToPoly deg20Row4QCoeffs,
        intListToPoly deg20Row5QCoeffs, intListToPoly deg20Row6QCoeffs,
        intListToPoly deg20Row7QCoeffs, intListToPoly deg20Row8QCoeffs,
        intListToPoly deg20Row9QCoeffs, intListToPoly deg20Row10QCoeffs,
        intListToPoly deg20Row11QCoeffs, intListToPoly deg20Row12QCoeffs,
        intListToPoly deg20Row13QCoeffs, intListToPoly deg20Row14QCoeffs,
        intListToPoly deg20Row15QCoeffs, intListToPoly deg20Row16QCoeffs,
        intListToPoly deg20Row17QCoeffs, intListToPoly deg20Row18QCoeffs,
        intListToPoly deg20Row19QCoeffs, intListToPoly deg20Row20QCoeffs,
        intListToPoly deg20Row21QCoeffs, intListToPoly deg20Row22QCoeffs,
        intListToPoly deg20Row23QCoeffs, intListToPoly deg20Row24QCoeffs,
        intListToPoly deg20Row25QCoeffs, intListToPoly deg20Row26QCoeffs,
        intListToPoly deg20Row27QCoeffs, intListToPoly deg20Row28QCoeffs,
        intListToPoly deg20Row29QCoeffs, intListToPoly deg20Row30QCoeffs,
        intListToPoly deg20Row31QCoeffs, intListToPoly deg20Row32QCoeffs,
        intListToPoly deg20Row33QCoeffs, intListToPoly deg20Row34QCoeffs,
        intListToPoly deg20Row35QCoeffs, intListToPoly deg20Row36QCoeffs,
        intListToPoly deg20Row37QCoeffs, intListToPoly deg20Row38QCoeffs,
        intListToPoly deg20Row39QCoeffs, intListToPoly deg20Row40QCoeffs,
        intListToPoly deg20Row41QCoeffs, intListToPoly deg20Row42QCoeffs,
        intListToPoly deg20Row43QCoeffs, intListToPoly deg20Row44QCoeffs,
        intListToPoly deg20Row45QCoeffs]).getD i.val 0 := by rfl

/-- Table family of the `45` certified degree-`40` trace-`-3` Salem polynomials. -/
noncomputable def deg20PPoly (i : Fin 45) : ℤ[X] :=
  ([intListToPoly (selfRecipFromDescHalf deg20Row1PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row2PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row3PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row4PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row5PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row6PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row7PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row8PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row9PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row10PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row11PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row12PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row13PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row14PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row15PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row16PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row17PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row18PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row19PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row20PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row21PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row22PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row23PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row24PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row25PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row26PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row27PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row28PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row29PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row30PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row31PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row32PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row33PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row34PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row35PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row36PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row37PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row38PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row39PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row40PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row41PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row42PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row43PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row44PHalfCoeffs),
      intListToPoly (selfRecipFromDescHalf deg20Row45PHalfCoeffs)]).getD i.val 0

/-- Definitional expansion of `deg20PPoly`. -/
theorem deg20PPoly_def :
    deg20PPoly = fun i : Fin 45 ↦
      ([intListToPoly (selfRecipFromDescHalf deg20Row1PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row2PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row3PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row4PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row5PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row6PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row7PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row8PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row9PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row10PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row11PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row12PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row13PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row14PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row15PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row16PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row17PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row18PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row19PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row20PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row21PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row22PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row23PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row24PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row25PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row26PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row27PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row28PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row29PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row30PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row31PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row32PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row33PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row34PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row35PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row36PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row37PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row38PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row39PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row40PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row41PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row42PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row43PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row44PHalfCoeffs),
        intListToPoly (selfRecipFromDescHalf deg20Row45PHalfCoeffs)]).getD i.val 0 := by rfl

/-- Table approximations for the `45` certified degree-`40` Salem numbers. -/
noncomputable def deg20Approx (i : Fin 45) : ℝ :=
  ([(3.8007708538 : ℝ), (3.7206401214 : ℝ), (3.7193813271 : ℝ), (3.7085516704 : ℝ),
      (3.6933302502 : ℝ), (3.6222259269 : ℝ), (3.5263915198 : ℝ), (3.4775939743 : ℝ),
      (3.4505894081 : ℝ), (3.4416559110 : ℝ), (3.4415063642 : ℝ), (3.4387135979 : ℝ),
      (3.4313736405 : ℝ), (3.4226176184 : ℝ), (3.3753589936 : ℝ), (3.3596154717 : ℝ),
      (3.3686279815 : ℝ), (3.3601726633 : ℝ), (3.3538404471 : ℝ), (3.3390688183 : ℝ),
      (3.0674618430 : ℝ), (3.0404935832 : ℝ), (3.0329139322 : ℝ), (3.0324565729 : ℝ),
      (2.9406722181 : ℝ), (2.9384433127 : ℝ), (2.9383434641 : ℝ), (2.9382595870 : ℝ),
      (2.9382561494 : ℝ), (2.9339655654 : ℝ), (2.9358570973 : ℝ), (2.9281342716 : ℝ),
      (2.9161201862 : ℝ), (2.9120722906 : ℝ), (2.9121557127 : ℝ), (2.9098558542 : ℝ),
      (2.8817787817 : ℝ), (2.8785434334 : ℝ), (2.6316862080 : ℝ), (2.6296111462 : ℝ),
      (2.6188371017 : ℝ), (2.5752377703 : ℝ), (2.5602938026 : ℝ), (2.5347241894 : ℝ),
      (2.4352709937 : ℝ)]).getD i.val 0

/-- Definitional expansion of `deg20Approx`. -/
theorem deg20Approx_def :
    deg20Approx = fun i : Fin 45 ↦
      ([(3.8007708538 : ℝ), (3.7206401214 : ℝ), (3.7193813271 : ℝ), (3.7085516704 : ℝ),
        (3.6933302502 : ℝ), (3.6222259269 : ℝ), (3.5263915198 : ℝ), (3.4775939743 : ℝ),
        (3.4505894081 : ℝ), (3.4416559110 : ℝ), (3.4415063642 : ℝ), (3.4387135979 : ℝ),
        (3.4313736405 : ℝ), (3.4226176184 : ℝ), (3.3753589936 : ℝ), (3.3596154717 : ℝ),
        (3.3686279815 : ℝ), (3.3601726633 : ℝ), (3.3538404471 : ℝ), (3.3390688183 : ℝ),
        (3.0674618430 : ℝ), (3.0404935832 : ℝ), (3.0329139322 : ℝ), (3.0324565729 : ℝ),
        (2.9406722181 : ℝ), (2.9384433127 : ℝ), (2.9383434641 : ℝ), (2.9382595870 : ℝ),
        (2.9382561494 : ℝ), (2.9339655654 : ℝ), (2.9358570973 : ℝ), (2.9281342716 : ℝ),
        (2.9161201862 : ℝ), (2.9120722906 : ℝ), (2.9121557127 : ℝ), (2.9098558542 : ℝ),
        (2.8817787817 : ℝ), (2.8785434334 : ℝ), (2.6316862080 : ℝ), (2.6296111462 : ℝ),
        (2.6188371017 : ℝ), (2.5752377703 : ℝ), (2.5602938026 : ℝ), (2.5347241894 : ℝ),
        (2.4352709937 : ℝ)]).getD i.val 0 := by rfl

end TableFamilies

section AggregationHelpers

private lemma ordered_gap_of_lt {n : ℕ} {approx : Fin n → ℝ} {order : List (Fin n)}
    (hlen : order.length = n)
    (hgap : ∀ k : Fin (n - 1),
      approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        approx (order[k.val + 1]'(by omega))) :
    ∀ k₁ k₂ : ℕ, (hlt : k₁ < k₂) → (hk₂ : k₂ < order.length) →
      approx (order[k₁]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤ approx (order[k₂]'hk₂) := by
  intro k₁ k₂ hlt hk₂
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction m with
  | zero =>
    have hm : k₁ < n - 1 := by omega
    exact hgap ⟨k₁, hm⟩
  | succ m ih =>
    have hk_prev : k₁ + m + 1 < order.length := by omega
    have hprev := ih (by omega) hk_prev
    have hm : k₁ + m + 1 < n - 1 := by omega
    have hstep := hgap ⟨k₁ + m + 1, hm⟩
    have hpos : (0 : ℝ) < 2 * (10 : ℝ) ^ (-10 : ℤ) := by positivity
    have heq : k₁ + m + 1 + 1 = k₁ + (m + 1) + 1 := by omega
    have hstep' : approx (order[k₁ + m + 1]'hk_prev) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        approx (order[k₁ + (m + 1) + 1]'hk₂) := by
      simpa only [heq] using hstep
    linarith

private lemma extract_salem_family {d n : ℕ}
    {Q P : Fin n → ℤ[X]} {bound : ℝ} {approx : Fin n → ℝ}
    (hrows : ∀ i : Fin n, IsTraceNegThreeSalemPair d (Q i) (P i) bound (approx i))
    (order : List (Fin n)) (hlen : order.length = n)
    (hmem : ∀ i : Fin n, i ∈ order)
    (hgap : ∀ k : Fin (n - 1),
      approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        approx (order[k.val + 1]'(by omega))) :
    Function.Injective Q ∧ Function.Injective P ∧
      ∃ β : Fin n → ℝ, Function.Injective β ∧
        ∀ i : Fin n, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = P i ∧
          (minpoly ℤ (β i)).natDegree = 2 * d ∧
          -((minpoly ℤ (β i)).coeff (2 * d - 1)) = -3 ∧
          |β i - approx i| < (10 : ℝ) ^ (-10 : ℤ) := by
  classical
  have hrows' := fun i ↦ (isTraceNegThreeSalemPair_iff d (Q i) (P i) bound (approx i)).mp (hrows i)
  let β : Fin n → ℝ := fun i ↦ Classical.choose (hrows' i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβ_spec : ∀ i : Fin n,
      1 < β i ∧ aeval (β i) (P i) = 0 ∧ (β i).IsSalem ∧ minpoly ℤ (β i) = P i ∧
        minpoly ℚ (β i) = (P i).map (Int.castRingHom ℚ) ∧
        (∀ x : ℝ, 1 < x → aeval x (P i) = 0 → x = β i) ∧
        |β i - approx i| < (10 : ℝ) ^ (-10 : ℤ) :=
    fun i ↦ Classical.choose_spec (hrows' i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβ_lt_of_sep : ∀ {i j : Fin n},
      approx i + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤ approx j → β i < β j := by
    intro i j hsep
    have hi := (abs_sub_lt_iff.mp (hβ_spec i).2.2.2.2.2.2).1
    have hj := (abs_sub_lt_iff.mp (hβ_spec j).2.2.2.2.2.2).2
    linarith
  have hβ_inj : Function.Injective β := by
    intro i j hij
    by_contra hne
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.mem_iff_getElem.mp (hmem i)
    obtain ⟨k₂, hk₂, hk₂_eq⟩ := List.mem_iff_getElem.mp (hmem j)
    have hk_ne : k₁ ≠ k₂ := fun hkk ↦ hne (by rw [← hk₁_eq, ← hk₂_eq]; simp [hkk])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hsep := ordered_gap_of_lt hlen hgap k₁ k₂ hlt hk₂
      rw [hk₁_eq, hk₂_eq] at hsep
      exact (hβ_lt_of_sep hsep).ne hij
    · have hsep := ordered_gap_of_lt hlen hgap k₂ k₁ hgt hk₁
      rw [hk₁_eq, hk₂_eq] at hsep
      exact (hβ_lt_of_sep hsep).ne hij.symm
  have hp_inj : Function.Injective P := by
    intro i j hij
    have hroot : aeval (β j) (P i) = 0 := by rw [hij]; exact (hβ_spec j).2.1
    have hEq := (hβ_spec i).2.2.2.2.2.1 (β j) (hβ_spec j).1 hroot
    exact hβ_inj hEq.symm
  have hq_inj : Function.Injective Q := by
    intro i j hij
    have hPi := (hrows' i).2.2.2.2.2.2.2.2.2.1
    have hPj := (hrows' j).2.2.2.2.2.2.2.2.2.1
    exact hp_inj (by rw [hPi, hPj, hij])
  refine ⟨hq_inj, hp_inj, β, hβ_inj, fun i ↦ ?_⟩
  have hP_deg : (P i).natDegree = 2 * d := (hrows' i).2.2.2.2.2.2.2.2.2.2.2.1
  have hP_tr : -((P i).coeff (2 * d - 1)) = -3 := (hrows' i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨(hβ_spec i).2.2.1, (hβ_spec i).1, (hβ_spec i).2.2.2.1, ?_, ?_,
    (hβ_spec i).2.2.2.2.2.2⟩
  · rw [(hβ_spec i).2.2.2.1, hP_deg]
  · rw [(hβ_spec i).2.2.2.1, hP_tr]

private lemma finset_of_salem_family {d n : ℕ} {T : ℤ} (hT : T = 2 * (d : ℤ) - 3)
    {Q P : Fin n → ℤ[X]} {bound : ℝ} {approx : Fin n → ℝ}
    (hrows : ∀ i : Fin n, IsTraceNegThreeSalemPair d (Q i) (P i) bound (approx i))
    {β : Fin n → ℝ} (hβ_inj : Function.Injective β)
    (hβ : ∀ i : Fin n, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = P i ∧
      (minpoly ℤ (β i)).natDegree = 2 * d ∧
      -((minpoly ℤ (β i)).coeff (2 * d - 1)) = -3 ∧ |β i - approx i| < (10 : ℝ) ^ (-10 : ℤ)) :
    ∃ S : Finset ℝ, S.card = n ∧ ∀ x ∈ S,
      x.IsSalem ∧ (minpoly ℤ x).natDegree = 2 * d ∧
        -((minpoly ℤ x).coeff (2 * d - 1)) = -3 ∧
        let Q₀ := shiftedReciprocalTrace d (minpoly ℤ x)
        Q₀.Monic ∧ Q₀.natDegree = d ∧ -(Q₀.coeff (d - 1)) = T ∧
          (Q₀.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
          (Q₀.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
          (Q₀.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
          ∀ r ∈ (Q₀.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < bound := by
  refine ⟨Finset.univ.image β, ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hsal, _, hmin, hdeg, htr, _⟩ := hβ i
    have hrow := (isTraceNegThreeSalemPair_iff d (Q i) (P i) bound (approx i)).mp (hrows i)
    obtain ⟨hQ_mon, hQ_deg, hQ_tr, _, _, hQ_tp, hIoo, hgt, hbounds, hP_lift, _⟩ := hrow
    have hQ₀ : shiftedReciprocalTrace d (minpoly ℤ (β i)) = Q i := by
      rw [hmin, hP_lift]
      exact shiftedReciprocalTrace_shiftedReciprocalLift hQ_deg.le
    refine ⟨hsal, hdeg, htr, ?_⟩
    dsimp only
    rw [hQ₀, hT]
    exact ⟨hQ_mon, hQ_deg, hQ_tr, hQ_tp, hIoo, hgt, hbounds⟩

end AggregationHelpers

section TableSummaries

/-- Certified degree-`34` (`d = 17`) trace-`-3` Salem pairs from the tables,
showing all `2` pairs `(Q_i, P_i)` and Salem roots `β_i` are pairwise distinct and
match the tabled approximations within `10 ^ (-10 : ℤ)`. -/
theorem table_deg34_salem_results :
    (∀ i : Fin 2,
      IsTraceNegThreeSalemPair 17 (deg17QPoly i) (deg17PPoly i) (6.69 : ℝ) (deg17Approx i)) ∧
      Function.Injective deg17QPoly ∧ Function.Injective deg17PPoly ∧
      ∃ β : Fin 2 → ℝ, Function.Injective β ∧
        ∀ i : Fin 2, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = deg17PPoly i ∧
          (minpoly ℤ (β i)).natDegree = 34 ∧
          -((minpoly ℤ (β i)).coeff 33) = -3 ∧
          |β i - deg17Approx i| < (10 : ℝ) ^ (-10 : ℤ) := by
  have hrows : ∀ i : Fin 2,
      IsTraceNegThreeSalemPair 17 (deg17QPoly i) (deg17PPoly i) (6.69 : ℝ)
        (deg17Approx i) := fun i ↦ match i with
    | ⟨0, _⟩ => deg17_row1_isSalem
    | ⟨1, _⟩ => deg17_row2_isSalem
  let order : List (Fin 2) :=
    [⟨1, by decide⟩, ⟨0, by decide⟩]
  have hlen : order.length = 2 := by decide
  have hmem : ∀ i : Fin 2, i ∈ order := by decide
  have hgap : ∀ k : Fin 1,
      deg17Approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        deg17Approx (order[k.val + 1]'(by omega)) := fun k ↦ by
    match k with
    | ⟨0, _⟩ => dsimp only [order, deg17Approx, List.getD]; norm_num
  obtain ⟨hq_inj, hp_inj, β, hβ_inj, hβ⟩ :=
    extract_salem_family hrows order hlen hmem hgap
  exact ⟨hrows, hq_inj, hp_inj, β, hβ_inj, hβ⟩

/-- Unconditional existence of a `2`-element `Finset ℝ` of degree-`34`
trace-`-3` Salem numbers whose shifted reciprocal traces are degree-`17` totally
positive polynomials with `d - 1` roots in `(0, 4)` and one root in `(4, 6.69)`. -/
theorem exists_deg34_salem_finset :
    ∃ S : Finset ℝ, S.card = 2 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 34 ∧
        -((minpoly ℤ β).coeff 33) = -3 ∧
        let Q := shiftedReciprocalTrace 17 (minpoly ℤ β)
        Q.Monic ∧ Q.natDegree = 17 ∧ -(Q.coeff 16) = 31 ∧
          (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = 16 ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
          ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (6.69 : ℝ) := by
  obtain ⟨hrows, _, _, β, hβ_inj, hβ⟩ := table_deg34_salem_results
  exact finset_of_salem_family (by norm_num) hrows hβ_inj hβ

/-- Certified degree-`36` (`d = 18`) trace-`-3` Salem pairs from the tables,
showing all `4` pairs `(Q_i, P_i)` and Salem roots `β_i` are pairwise distinct and
match the tabled approximations within `10 ^ (-10 : ℤ)`. -/
theorem table_deg36_salem_results :
    (∀ i : Fin 4,
      IsTraceNegThreeSalemPair 18 (deg18QPoly i) (deg18PPoly i) (7.11 : ℝ) (deg18Approx i)) ∧
      Function.Injective deg18QPoly ∧ Function.Injective deg18PPoly ∧
      ∃ β : Fin 4 → ℝ, Function.Injective β ∧
        ∀ i : Fin 4, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = deg18PPoly i ∧
          (minpoly ℤ (β i)).natDegree = 36 ∧
          -((minpoly ℤ (β i)).coeff 35) = -3 ∧
          |β i - deg18Approx i| < (10 : ℝ) ^ (-10 : ℤ) := by
  have hrows : ∀ i : Fin 4,
      IsTraceNegThreeSalemPair 18 (deg18QPoly i) (deg18PPoly i) (7.11 : ℝ)
        (deg18Approx i) := fun i ↦ match i with
    | ⟨0, _⟩ => deg18_row1_isSalem
    | ⟨1, _⟩ => deg18_row2_isSalem
    | ⟨2, _⟩ => deg18_row3_isSalem
    | ⟨3, _⟩ => deg18_row4_isSalem
  let order : List (Fin 4) :=
    [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  have hlen : order.length = 4 := by decide
  have hmem : ∀ i : Fin 4, i ∈ order := by decide
  have hgap : ∀ k : Fin 3,
      deg18Approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        deg18Approx (order[k.val + 1]'(by omega)) := fun k ↦ by
    match k with
    | ⟨0, _⟩ => dsimp only [order, deg18Approx, List.getD]; norm_num
    | ⟨1, _⟩ => dsimp only [order, deg18Approx, List.getD]; norm_num
    | ⟨2, _⟩ => dsimp only [order, deg18Approx, List.getD]; norm_num
  obtain ⟨hq_inj, hp_inj, β, hβ_inj, hβ⟩ :=
    extract_salem_family hrows order hlen hmem hgap
  exact ⟨hrows, hq_inj, hp_inj, β, hβ_inj, hβ⟩

/-- Unconditional existence of a `4`-element `Finset ℝ` of degree-`36`
trace-`-3` Salem numbers whose shifted reciprocal traces are degree-`18` totally
positive polynomials with `d - 1` roots in `(0, 4)` and one root in `(4, 7.11)`. -/
theorem exists_deg36_salem_finset :
    ∃ S : Finset ℝ, S.card = 4 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 36 ∧
        -((minpoly ℤ β).coeff 35) = -3 ∧
        let Q := shiftedReciprocalTrace 18 (minpoly ℤ β)
        Q.Monic ∧ Q.natDegree = 18 ∧ -(Q.coeff 17) = 33 ∧
          (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = 17 ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
          ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.11 : ℝ) := by
  obtain ⟨hrows, _, _, β, hβ_inj, hβ⟩ := table_deg36_salem_results
  exact finset_of_salem_family (by norm_num) hrows hβ_inj hβ

/-- Certified degree-`38` (`d = 19`) trace-`-3` Salem pairs from the tables,
showing all `14` pairs `(Q_i, P_i)` and Salem roots `β_i` are pairwise distinct and
match the tabled approximations within `10 ^ (-10 : ℤ)`. -/
theorem table_deg38_salem_results :
    (∀ i : Fin 14,
      IsTraceNegThreeSalemPair 19 (deg19QPoly i) (deg19PPoly i) (7.50 : ℝ) (deg19Approx i)) ∧
      Function.Injective deg19QPoly ∧ Function.Injective deg19PPoly ∧
      ∃ β : Fin 14 → ℝ, Function.Injective β ∧
        ∀ i : Fin 14, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = deg19PPoly i ∧
          (minpoly ℤ (β i)).natDegree = 38 ∧
          -((minpoly ℤ (β i)).coeff 37) = -3 ∧
          |β i - deg19Approx i| < (10 : ℝ) ^ (-10 : ℤ) := by
  have hrows : ∀ i : Fin 14,
      IsTraceNegThreeSalemPair 19 (deg19QPoly i) (deg19PPoly i) (7.50 : ℝ)
        (deg19Approx i) := fun i ↦ match i with
    | ⟨0, _⟩ => deg19_row1_isSalem
    | ⟨1, _⟩ => deg19_row2_isSalem
    | ⟨2, _⟩ => deg19_row3_isSalem
    | ⟨3, _⟩ => deg19_row4_isSalem
    | ⟨4, _⟩ => deg19_row5_isSalem
    | ⟨5, _⟩ => deg19_row6_isSalem
    | ⟨6, _⟩ => deg19_row7_isSalem
    | ⟨7, _⟩ => deg19_row8_isSalem
    | ⟨8, _⟩ => deg19_row9_isSalem
    | ⟨9, _⟩ => deg19_row10_isSalem
    | ⟨10, _⟩ => deg19_row11_isSalem
    | ⟨11, _⟩ => deg19_row12_isSalem
    | ⟨12, _⟩ => deg19_row13_isSalem
    | ⟨13, _⟩ => deg19_row14_isSalem
  let order : List (Fin 14) :=
    [⟨13, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨7, by decide⟩,
      ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩,
      ⟨0, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hlen : order.length = 14 := by decide
  have hmem : ∀ i : Fin 14, i ∈ order := by decide
  have hgap : ∀ k : Fin 13,
      deg19Approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        deg19Approx (order[k.val + 1]'(by omega)) := fun k ↦ by
    match k with
    | ⟨0, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨1, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨2, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨3, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨4, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨5, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨6, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨7, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨8, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨9, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨10, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨11, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
    | ⟨12, _⟩ => dsimp only [order, deg19Approx, List.getD]; norm_num
  obtain ⟨hq_inj, hp_inj, β, hβ_inj, hβ⟩ :=
    extract_salem_family hrows order hlen hmem hgap
  exact ⟨hrows, hq_inj, hp_inj, β, hβ_inj, hβ⟩

/-- Unconditional existence of a `14`-element `Finset ℝ` of degree-`38`
trace-`-3` Salem numbers whose shifted reciprocal traces are degree-`19` totally
positive polynomials with `d - 1` roots in `(0, 4)` and one root in `(4, 7.50)`. -/
theorem exists_deg38_salem_finset :
    ∃ S : Finset ℝ, S.card = 14 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 38 ∧
        -((minpoly ℤ β).coeff 37) = -3 ∧
        let Q := shiftedReciprocalTrace 19 (minpoly ℤ β)
        Q.Monic ∧ Q.natDegree = 19 ∧ -(Q.coeff 18) = 35 ∧
          (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = 18 ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
          ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.50 : ℝ) := by
  obtain ⟨hrows, _, _, β, hβ_inj, hβ⟩ := table_deg38_salem_results
  exact finset_of_salem_family (by norm_num) hrows hβ_inj hβ

/-- Certified degree-`40` (`d = 20`) trace-`-3` Salem pairs from the tables,
showing all `45` pairs `(Q_i, P_i)` and Salem roots `β_i` are pairwise distinct and
match the tabled approximations within `10 ^ (-10 : ℤ)`. -/
theorem table_deg40_salem_results :
    (∀ i : Fin 45,
      IsTraceNegThreeSalemPair 20 (deg20QPoly i) (deg20PPoly i) (7.86 : ℝ) (deg20Approx i)) ∧
      Function.Injective deg20QPoly ∧ Function.Injective deg20PPoly ∧
      ∃ β : Fin 45 → ℝ, Function.Injective β ∧
        ∀ i : Fin 45, (β i).IsSalem ∧ 1 < β i ∧ minpoly ℤ (β i) = deg20PPoly i ∧
          (minpoly ℤ (β i)).natDegree = 40 ∧
          -((minpoly ℤ (β i)).coeff 39) = -3 ∧
          |β i - deg20Approx i| < (10 : ℝ) ^ (-10 : ℤ) := by
  have hrows : ∀ i : Fin 45,
      IsTraceNegThreeSalemPair 20 (deg20QPoly i) (deg20PPoly i) (7.86 : ℝ)
        (deg20Approx i) := fun ⟨i, hi⟩ ↦ match i with
    | 0 => deg20_row1_isSalem
    | 1 => deg20_row2_isSalem
    | 2 => deg20_row3_isSalem
    | 3 => deg20_row4_isSalem
    | 4 => deg20_row5_isSalem
    | 5 => deg20_row6_isSalem
    | 6 => deg20_row7_isSalem
    | 7 => deg20_row8_isSalem
    | 8 => deg20_row9_isSalem
    | 9 => deg20_row10_isSalem
    | 10 => deg20_row11_isSalem
    | 11 => deg20_row12_isSalem
    | 12 => deg20_row13_isSalem
    | 13 => deg20_row14_isSalem
    | 14 => deg20_row15_isSalem
    | 15 => deg20_row16_isSalem
    | 16 => deg20_row17_isSalem
    | 17 => deg20_row18_isSalem
    | 18 => deg20_row19_isSalem
    | 19 => deg20_row20_isSalem
    | 20 => deg20_row21_isSalem
    | 21 => deg20_row22_isSalem
    | 22 => deg20_row23_isSalem
    | 23 => deg20_row24_isSalem
    | 24 => deg20_row25_isSalem
    | 25 => deg20_row26_isSalem
    | 26 => deg20_row27_isSalem
    | 27 => deg20_row28_isSalem
    | 28 => deg20_row29_isSalem
    | 29 => deg20_row30_isSalem
    | 30 => deg20_row31_isSalem
    | 31 => deg20_row32_isSalem
    | 32 => deg20_row33_isSalem
    | 33 => deg20_row34_isSalem
    | 34 => deg20_row35_isSalem
    | 35 => deg20_row36_isSalem
    | 36 => deg20_row37_isSalem
    | 37 => deg20_row38_isSalem
    | 38 => deg20_row39_isSalem
    | 39 => deg20_row40_isSalem
    | 40 => deg20_row41_isSalem
    | 41 => deg20_row42_isSalem
    | 42 => deg20_row43_isSalem
    | 43 => deg20_row44_isSalem
    | 44 => deg20_row45_isSalem
    | _ + 45 => (Nat.not_lt_of_le (Nat.le_add_left 45 _) hi).elim
  let order : List (Fin 45) :=
    [⟨44, by decide⟩, ⟨43, by decide⟩, ⟨42, by decide⟩, ⟨41, by decide⟩, ⟨40, by decide⟩,
      ⟨39, by decide⟩, ⟨38, by decide⟩, ⟨37, by decide⟩, ⟨36, by decide⟩, ⟨35, by decide⟩,
      ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨32, by decide⟩, ⟨31, by decide⟩, ⟨29, by decide⟩,
      ⟨30, by decide⟩, ⟨28, by decide⟩, ⟨27, by decide⟩, ⟨26, by decide⟩, ⟨25, by decide⟩,
      ⟨24, by decide⟩, ⟨23, by decide⟩, ⟨22, by decide⟩, ⟨21, by decide⟩, ⟨20, by decide⟩,
      ⟨19, by decide⟩, ⟨18, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨16, by decide⟩,
      ⟨14, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩,
      ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩,
      ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
  have hlen : order.length = 45 := by decide
  have hmem : ∀ i : Fin 45, i ∈ order := by decide
  have hgap : ∀ k : Fin 44,
      deg20Approx (order[k.val]'(by omega)) + 2 * (10 : ℝ) ^ (-10 : ℤ) ≤
        deg20Approx (order[k.val + 1]'(by omega)) := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 1 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 2 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 3 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 4 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 5 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 6 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 7 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 8 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 9 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 10 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 11 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 12 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 13 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 14 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 15 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 16 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 17 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 18 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 19 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 20 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 21 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 22 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 23 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 24 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 25 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 26 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 27 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 28 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 29 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 30 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 31 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 32 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 33 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 34 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 35 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 36 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 37 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 38 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 39 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 40 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 41 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 42 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | 43 => dsimp only [order, deg20Approx, List.getD]; norm_num
    | _ + 44 => exact (Nat.not_lt_of_le (Nat.le_add_left 44 _) hk).elim
  obtain ⟨hq_inj, hp_inj, β, hβ_inj, hβ⟩ :=
    extract_salem_family hrows order hlen hmem hgap
  exact ⟨hrows, hq_inj, hp_inj, β, hβ_inj, hβ⟩

/-- Unconditional existence of a `45`-element `Finset ℝ` of degree-`40`
trace-`-3` Salem numbers whose shifted reciprocal traces are degree-`20` totally
positive polynomials with `d - 1` roots in `(0, 4)` and one root in `(4, 7.86)`. -/
theorem exists_deg40_salem_finset :
    ∃ S : Finset ℝ, S.card = 45 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 40 ∧
        -((minpoly ℤ β).coeff 39) = -3 ∧
        let Q := shiftedReciprocalTrace 20 (minpoly ℤ β)
        Q.Monic ∧ Q.natDegree = 20 ∧ -(Q.coeff 19) = 37 ∧
          (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = 19 ∧
          (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
          ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.86 : ℝ) := by
  obtain ⟨hrows, _, _, β, hβ_inj, hβ⟩ := table_deg40_salem_results
  exact finset_of_salem_family (by norm_num) hrows hβ_inj hβ

/-- Unconditional existence of `65` pairwise distinct Salem numbers of trace `-3` across degrees
`34` (`2`), `36` (`4`), `38` (`14`), and `40` (`45`). -/
theorem exists_all65_salem_finset :
    ∃ S : Finset ℝ, S.card = 65 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree ∈ ({34, 36, 38, 40} : Finset ℕ) ∧
        -((minpoly ℤ β).coeff ((minpoly ℤ β).natDegree - 1)) = -3 := by
  obtain ⟨S₁, hS₁_card, hS₁⟩ := exists_deg34_salem_finset
  obtain ⟨S₂, hS₂_card, hS₂⟩ := exists_deg36_salem_finset
  obtain ⟨S₃, hS₃_card, hS₃⟩ := exists_deg38_salem_finset
  obtain ⟨S₄, hS₄_card, hS₄⟩ := exists_deg40_salem_finset
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h₁ := (hS₁ x hx₁).2.1
    have h₂ := (hS₂ x hx₂).2.1
    omega
  have h13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun x hx₁ hx₃ ↦ by
    have h₁ := (hS₁ x hx₁).2.1
    have h₃ := (hS₃ x hx₃).2.1
    omega
  have h23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx₂ hx₃ ↦ by
    have h₂ := (hS₂ x hx₂).2.1
    have h₃ := (hS₃ x hx₃).2.1
    omega
  have h14 : Disjoint S₁ S₄ := Finset.disjoint_left.mpr fun x hx₁ hx₄ ↦ by
    have h₁ := (hS₁ x hx₁).2.1
    have h₄ := (hS₄ x hx₄).2.1
    omega
  have h24 : Disjoint S₂ S₄ := Finset.disjoint_left.mpr fun x hx₂ hx₄ ↦ by
    have h₂ := (hS₂ x hx₂).2.1
    have h₄ := (hS₄ x hx₄).2.1
    omega
  have h34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun x hx₃ hx₄ ↦ by
    have h₃ := (hS₃ x hx₃).2.1
    have h₄ := (hS₄ x hx₄).2.1
    omega
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, ?_, fun β hβ ↦ ?_⟩
  · have h123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    have h1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
    rw [Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
      Finset.card_union_of_disjoint h12, hS₁_card, hS₂_card, hS₃_card, hS₄_card]
  · simp only [Finset.mem_union] at hβ
    rcases hβ with ((hβ | hβ) | hβ) | hβ
    · obtain ⟨hsal, hdeg, htr, _⟩ := hS₁ β hβ
      exact ⟨hsal, by simp [hdeg], by simpa [hdeg] using htr⟩
    · obtain ⟨hsal, hdeg, htr, _⟩ := hS₂ β hβ
      exact ⟨hsal, by simp [hdeg], by simpa [hdeg] using htr⟩
    · obtain ⟨hsal, hdeg, htr, _⟩ := hS₃ β hβ
      exact ⟨hsal, by simp [hdeg], by simpa [hdeg] using htr⟩
    · obtain ⟨hsal, hdeg, htr, _⟩ := hS₄ β hβ
      exact ⟨hsal, by simp [hdeg], by simpa [hdeg] using htr⟩

end TableSummaries

section PaperSynthesis

/-- Table 1 unconditional root-interval summary for degrees `d = 17, 18, 19, 20` and traces
`2d - 3 = 31, 33, 35, 37`. -/
theorem table1_flammang_bounds :
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 17 → -(Q.coeff 16) = 31 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (6.69 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 18 → -(Q.coeff 17) = 33 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.11 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 19 → -(Q.coeff 18) = 35 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.50 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 20 → -(Q.coeff 19) = 37 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.86 : ℝ)) :=
  ⟨fun _Q hm hd ht htp hi ↦ table1_deg17_root_interval hm hd ht htp hi,
    fun _Q hm hd ht htp hi ↦ table1_deg18_root_interval hm hd ht htp hi,
    fun _Q hm hd ht htp hi ↦ table1_deg19_root_interval hm hd ht htp hi,
    fun _Q hm hd ht htp hi ↦ table1_deg20_root_interval hm hd ht htp hi⟩

/-- Table 1 root-interval summary for degrees `d = 17, 18, 19, 20` and traces
`2d - 3 = 31, 33, 35, 37`. Preserves the legacy declaration name unconditionally (now
discharged without `FlammangAuxFunctionHypothesis` assumptions via `table1_flammang_bounds`). -/
theorem table1_flammang_conditional_bounds :
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 17 → -(Q.coeff 16) = 31 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (6.69 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 18 → -(Q.coeff 17) = 33 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.11 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 19 → -(Q.coeff 18) = 35 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.50 : ℝ)) ∧
    (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 20 → -(Q.coeff 19) = 37 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.86 : ℝ)) :=
  table1_flammang_bounds

/-- Full unconditional synthesis of the paper's proved results under standard Lean axioms:
Section 1 Salem polynomial families (`quarticSalemPoly` and `sexticZeroTracePoly`), Section 2.1
bidirectionality for trace `-3` (`salem_trace_neg_three_forward`,
`salem_trace_neg_three_converse`), Section 2.2 Table 1 root-interval bounds
(`table1_deg17_root_interval`–`table1_deg20_root_interval`), unconditional Smyth bound and
alternating-sign linear feasibility criterion, and all 65 certified distinct trace-`-3` Salem
numbers across degrees `34`, `36`, `38`, and `40`. -/
theorem paper_unconditional_summary :
    (∀ n : ℕ, 1 ≤ n → ∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = quarticSalemPoly n ∧
      -(quarticSalemPoly n).coeff 3 = (n : ℤ)) ∧
    (∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = sexticZeroTracePoly ∧
      -(sexticZeroTracePoly.coeff 5) = 0) ∧
    (∀ (β : ℝ) (d : ℕ), β.IsSalem → (minpoly ℤ β).natDegree = 2 * d →
      -((minpoly ℤ β).coeff (2 * d - 1)) = -3 →
      let Q := shiftedReciprocalTrace d (minpoly ℤ β)
      2 ≤ d ∧ Q.Monic ∧ Q.natDegree = d ∧ -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 ∧
        (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
        (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
        (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
        shiftedReciprocalLift d Q = minpoly ℤ β) ∧
    (∀ (d : ℕ) (Q : ℤ[X]), 2 ≤ d → Q.Monic → Q.natDegree = d →
      -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 →
      Irreducible (Q.map (Int.castRingHom ℚ)) → (Q.map (algebraMap ℤ ℝ)).Splits →
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 →
      (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 →
      ∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = shiftedReciprocalLift d Q ∧
        -((minpoly ℤ β).coeff (2 * d - 1)) = -3) ∧
    ((∀ Q : ℤ[X], Q.Monic → Q.natDegree = 17 → -(Q.coeff 16) = 31 →
        (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
        ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (6.69 : ℝ)) ∧
      (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 18 → -(Q.coeff 17) = 33 →
        (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
        ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.11 : ℝ)) ∧
      (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 19 → -(Q.coeff 18) = 35 →
        (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
        ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.50 : ℝ)) ∧
      (∀ Q : ℤ[X], Q.Monic → Q.natDegree = 20 → -(Q.coeff 19) = 37 →
        (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
        ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.86 : ℝ))) ∧
    (∀ (d : ℕ) (Q : ℤ[X]), 2 ≤ d → Q.Monic → Q.natDegree = d →
      -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 →
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (15 / 7 : ℝ) * (d : ℝ) - 5) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (Q : ℤ[X]), Q.Monic → Q.natDegree = d →
      ∀ (s : Fin (d + 1) → ℝ), StrictMono s → 0 ≤ s 0 → s ⟨d - 1, by omega⟩ = 4 →
      ∀ (R : ℝ), s ⟨d, Nat.lt_succ_self d⟩ = R →
      (∀ i : Fin (d + 1),
        0 < (-1 : ℝ) ^ (d - i.val) * (Q.map (algebraMap ℤ ℝ)).eval (s i)) →
      let QR := Q.map (algebraMap ℤ ℝ)
      QR.IsTotallyPositive ∧ QR.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
        QR.roots.countP (4 < ·) = 1 ∧ (∀ r ∈ QR.roots, 0 < r ∧ r < R)) ∧
    (∃ S : Finset ℝ, S.card = 65 ∧ ∀ β ∈ S,
      β.IsSalem ∧ (minpoly ℤ β).natDegree ∈ ({34, 36, 38, 40} : Finset ℕ) ∧
        -((minpoly ℤ β).coeff ((minpoly ℤ β).natDegree - 1)) = -3) := by
  refine ⟨?_, ?_, ?_, ?_, table1_flammang_bounds, ?_, ?_, exists_all65_salem_finset⟩
  · intro n hn
    obtain ⟨β, h1, hsal, hmin, htr, _⟩ := quarticSalemPoly_isSalem hn
    exact ⟨β, h1, hsal, hmin, htr⟩
  · obtain ⟨β, h1, hsal, hmin, htr, _⟩ := sexticZeroTracePoly_isSalem
    exact ⟨β, h1, hsal, hmin, htr⟩
  · intro β d hβ hdeg htr
    obtain ⟨hd2, hmon, hQd, hQt, _, _, htp, hIoo, hgt, _, hlift⟩ :=
      salem_trace_neg_three_forward hβ hdeg htr
    exact ⟨hd2, hmon, hQd, hQt, htp, hIoo, hgt, hlift⟩
  · intro d Q hd hmon hdeg htr hirr hsplit hIoo hgt
    obtain ⟨_, _, _, hPtr, _, _, β, h1, hsal, hmin, _⟩ :=
      salem_trace_neg_three_converse hd hmon hdeg htr hirr hsplit hIoo hgt
    refine ⟨β, h1, hsal, hmin, ?_⟩
    rw [hmin]
    exact hPtr
  · intro d Q hd hmon hdeg htr htp hirr
    exact table1_unconditional_smyth_bound hd hmon hdeg htr htp hirr
  · intro d hd Q hmon hdeg s hs hs0 hs4 R hsR hsgn
    obtain ⟨htp, _, _, hIoo, hgt, hbounds, _⟩ :=
      alternatingSigns_linear_feasibility hd hmon hdeg hs hs0 hs4 hsR hsgn
    exact ⟨htp, hIoo, hgt, hbounds⟩

end PaperSynthesis

end Papers.arxiv_2404_03288

end
