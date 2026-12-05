module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "Affine relationships between steady currents", arXiv:2412.05019 (v1),
   https://arxiv.org/abs/2412.05019, DOI: https://doi.org/10.1088/1751-8121/adc8ea. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05019.Defs

/-!
# Three-Loop Nine-Vertex Example of Current Nonadditivity

Formalizes Example 5.1 (`\label{exthreeloops}`, Figure `threeloops`, `\eqref{rateex}`, and
`\eqref{j1}`–`\eqref{j3}`) of `arXiv:2412.05019v1`: a continuous-time Markov jump process on a
9-vertex graph composed of three directed triangles (`1-2-3`, `4-6-5`, `7-8-9`, indexed `0..8` in
`Fin 9`) connected by bridges `3-4` (`2-3`) and `6-7` (`5-6`), demonstrating that the affine
current-current susceptibility across multiple removed edges is nonadditive.

## Main declarations

- `threeLoopsRate`, `threeLoopsRateNo12`, `threeLoopsRateNo89`, `threeLoopsRateNo12No89`:
  transition rate matrices for $G$, $G^0_1$, $G^0_2$, and $G^0_3$.
- `threeLoopsStationary`, `threeLoopsStationaryNo12`, `threeLoopsStationaryNo89`,
  `threeLoopsStationaryNo12No89`: exact stationary distributions of $G$, $G^0_1$, $G^0_2$, $G^0_3$.
- `threeLoopsEdgeSusceptibility`: single-edge current-current susceptibility
  $\lambda^0(ab, (x,y))$.
- `threeLoops_current_46`, `threeLoops_current_12`, `threeLoops_current_89`: exact steady currents
  $j(4,6) = j(1,2) = j(8,9) = 1/9$ in $G$.
- `threeLoopsNo12_current_46`, `threeLoopsNo12_susceptibility_12_46`, `threeLoops_affine_j1`:
  single-edge affine relation `\eqref{j1}` for $G^0_1$.
- `threeLoopsNo89_current_46`, `threeLoopsNo89_susceptibility_89_46`, `threeLoops_affine_j2`:
  single-edge affine relation `\eqref{j2}` for $G^0_2$.
- `threeLoopsNo12No89_current_46`, `threeLoopsNo12No89_susceptibility_12_46`,
  `threeLoopsNo12No89_susceptibility_89_46`, `threeLoops_affine_j3`: multi-edge affine relation
  `\eqref{j3}` for $G^0_3$.
- `threeLoops_nonadditivity`: inequality showing `\eqref{j3}` is not the sum of `\eqref{j1}` and
  `\eqref{j2}`.

## Source correspondence

`current_main.tex` (`arXiv:2412.05019v1`):
- Example 5.1 (`\label{exthreeloops}`, Figure `threeloops`): `threeLoopsRate` (`\eqref{rateex}`),
  `threeLoopsRateNo12`, `threeLoopsRateNo89`, `threeLoopsRateNo12No89`,
  `threeLoops_current_46` ($j(4,6) = 1/9$), `threeLoops_affine_j1` (`\eqref{j1}`),
  `threeLoops_affine_j2` (`\eqref{j2}`), `threeLoops_affine_j3` (`\eqref{j3}`), and
  `threeLoops_nonadditivity`.

## Formalization Notes

In `\eqref{rateex}`, the source text inadvertently repeated `k_{46}=k_{65}=k_{54}` on the `= 1`
line and wrote `k_{46}=1` instead of `k_{43}=1` for the reverse transitions of the central loop
`4-6-5` and bridge `3-4`; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2412_05019

noncomputable section

/-! ### 1. Transition Rate Matrices and Stationary Distributions -/

section Definitions

/-- Transition rate matrix $k(u,v)$ (`\eqref{rateex}`) on the 9-vertex three-triangle graph
(`0..8` corresponding to vertices `1..9`): clockwise/forward cycle rates equal $2$ on `1-2-3-1`,
`4-6-5-4`, and `7-8-9-7`, reverse rates equal $1$, bridges `3-4` and `6-7` have rate $1$ in
both directions, and all other entries vanish. -/
@[expose] def threeLoopsRate (u v : Fin 9) : ℝ :=
  match u.1, v.1 with
  | 0, 1 | 1, 2 | 2, 0 => 2
  | 1, 0 | 0, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 1
  | 3, 5 | 5, 4 | 4, 3 => 2
  | 5, 3 | 4, 5 | 3, 4 => 1
  | 5, 6 | 6, 5 => 1
  | 6, 7 | 7, 8 | 8, 6 => 2
  | 7, 6 | 6, 8 | 8, 7 => 1
  | _, _ => 0

theorem threeLoopsRate_def :
    threeLoopsRate = fun u v : Fin 9 ↦
      match u.1, v.1 with
      | 0, 1 | 1, 2 | 2, 0 => 2
      | 1, 0 | 0, 2 | 2, 1 => 1
      | 2, 3 | 3, 2 => 1
      | 3, 5 | 5, 4 | 4, 3 => 2
      | 5, 3 | 4, 5 | 3, 4 => 1
      | 5, 6 | 6, 5 => 1
      | 6, 7 | 7, 8 | 8, 6 => 2
      | 7, 6 | 6, 8 | 8, 7 => 1
      | _, _ => 0 := rfl

@[simp, grind =]
theorem threeLoopsRate_apply (u v : Fin 9) :
    threeLoopsRate u v =
      match u.1, v.1 with
      | 0, 1 | 1, 2 | 2, 0 => 2
      | 1, 0 | 0, 2 | 2, 1 => 1
      | 2, 3 | 3, 2 => 1
      | 3, 5 | 5, 4 | 4, 3 => 2
      | 5, 3 | 4, 5 | 3, 4 => 1
      | 5, 6 | 6, 5 => 1
      | 6, 7 | 7, 8 | 8, 6 => 2
      | 7, 6 | 6, 8 | 8, 7 => 1
      | _, _ => 0 := rfl

/-- Unperturbed transition rate matrix $k^0_1$ for $G^0_1$, obtained from `threeLoopsRate` by
removing the channel $1 \leftrightarrow 2$ (`0 ↔ 1`). -/
@[expose] def threeLoopsRateNo12 (u v : Fin 9) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0 else threeLoopsRate u v

theorem threeLoopsRateNo12_def :
    threeLoopsRateNo12 = fun u v : Fin 9 ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0 else threeLoopsRate u v := rfl

@[simp, grind =]
theorem threeLoopsRateNo12_apply (u v : Fin 9) :
    threeLoopsRateNo12 u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0 else threeLoopsRate u v := rfl

/-- Unperturbed transition rate matrix $k^0_2$ for $G^0_2$, obtained from `threeLoopsRate` by
removing the channel $8 \leftrightarrow 9$ (`7 ↔ 8`). -/
@[expose] def threeLoopsRateNo89 (u v : Fin 9) : ℝ :=
  if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0 else threeLoopsRate u v

theorem threeLoopsRateNo89_def :
    threeLoopsRateNo89 = fun u v : Fin 9 ↦
      if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0 else threeLoopsRate u v := rfl

@[simp, grind =]
theorem threeLoopsRateNo89_apply (u v : Fin 9) :
    threeLoopsRateNo89 u v =
      if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0 else threeLoopsRate u v := rfl

/-- Unperturbed transition rate matrix $k^0_3$ for $G^0_3$, obtained from `threeLoopsRate` by
removing both channels $1 \leftrightarrow 2$ (`0 ↔ 1`) and $8 \leftrightarrow 9$ (`7 ↔ 8`). -/
@[expose] def threeLoopsRateNo12No89 (u v : Fin 9) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0
  else threeLoopsRate u v

theorem threeLoopsRateNo12No89_def :
    threeLoopsRateNo12No89 = fun u v : Fin 9 ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0
      else threeLoopsRate u v := rfl

@[simp, grind =]
theorem threeLoopsRateNo12No89_apply (u v : Fin 9) :
    threeLoopsRateNo12No89 u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 0
      else threeLoopsRate u v := rfl

/-- Uniform stationary distribution $\rho(x) = 1/9$ of the full graph $G$. -/
@[expose] def threeLoopsStationary (_ : Fin 9) : ℝ := 1 / 9

theorem threeLoopsStationary_def : threeLoopsStationary = fun _ : Fin 9 ↦ (1 / 9 : ℝ) := rfl

@[simp, grind =]
theorem threeLoopsStationary_apply (x : Fin 9) : threeLoopsStationary x = 1 / 9 := rfl

/-- Stationary distribution $\rho^0_1 = (4/19, 1/19, 2/19, \dots, 2/19)$ of $G^0_1$. -/
@[expose] def threeLoopsStationaryNo12 (x : Fin 9) : ℝ :=
  match x.1 with
  | 0 => 4 / 19
  | 1 => 1 / 19
  | _ => 2 / 19

theorem threeLoopsStationaryNo12_def :
    threeLoopsStationaryNo12 = fun x : Fin 9 ↦
      match x.1 with
      | 0 => 4 / 19
      | 1 => 1 / 19
      | _ => 2 / 19 := rfl

@[simp, grind =]
theorem threeLoopsStationaryNo12_apply (x : Fin 9) :
    threeLoopsStationaryNo12 x =
      match x.1 with
      | 0 => 4 / 19
      | 1 => 1 / 19
      | _ => 2 / 19 := rfl

/-- Stationary distribution $\rho^0_2 = (2/19, \dots, 2/19, 4/19, 1/19)$ of $G^0_2$. -/
@[expose] def threeLoopsStationaryNo89 (x : Fin 9) : ℝ :=
  match x.1 with
  | 7 => 4 / 19
  | 8 => 1 / 19
  | _ => 2 / 19

theorem threeLoopsStationaryNo89_def :
    threeLoopsStationaryNo89 = fun x : Fin 9 ↦
      match x.1 with
      | 7 => 4 / 19
      | 8 => 1 / 19
      | _ => 2 / 19 := rfl

@[simp, grind =]
theorem threeLoopsStationaryNo89_apply (x : Fin 9) :
    threeLoopsStationaryNo89 x =
      match x.1 with
      | 7 => 4 / 19
      | 8 => 1 / 19
      | _ => 2 / 19 := rfl

/-- Stationary distribution $\rho^0_3 = (2/10, 1/20, 1/10, \dots, 1/10, 2/10, 1/20)$ of
$G^0_3$. -/
@[expose] def threeLoopsStationaryNo12No89 (x : Fin 9) : ℝ :=
  match x.1 with
  | 0 | 7 => 2 / 10
  | 1 | 8 => 1 / 20
  | _ => 1 / 10

theorem threeLoopsStationaryNo12No89_def :
    threeLoopsStationaryNo12No89 = fun x : Fin 9 ↦
      match x.1 with
      | 0 | 7 => 2 / 10
      | 1 | 8 => 1 / 20
      | _ => 1 / 10 := rfl

@[simp, grind =]
theorem threeLoopsStationaryNo12No89_apply (x : Fin 9) :
    threeLoopsStationaryNo12No89 x =
      match x.1 with
      | 0 | 7 => 2 / 10
      | 1 | 8 => 1 / 20
      | _ => 1 / 10 := rfl

/-- Single-edge current-current susceptibility $\lambda^0(ab, (x,y)) = k^0(x,y)\rho^0(x)
(\tau^0(a,x) - \tau^0(b,x)) - k^0(y,x)\rho^0(y)(\tau^0(a,y) - \tau^0(b,y))$ in terms of mean
first-passage times $\tau^0$. -/
@[expose] def threeLoopsEdgeSusceptibility (k₀ : Fin 9 → Fin 9 → ℝ) (ρ₀ : Fin 9 → ℝ)
    (τ₀ : Fin 9 → Fin 9 → ℝ) (a b x y : Fin 9) : ℝ :=
  k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y)

theorem threeLoopsEdgeSusceptibility_def (k₀ : Fin 9 → Fin 9 → ℝ) (ρ₀ : Fin 9 → ℝ)
    (τ₀ : Fin 9 → Fin 9 → ℝ) (a b x y : Fin 9) :
    threeLoopsEdgeSusceptibility k₀ ρ₀ τ₀ a b x y =
      k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y) := rfl

@[simp, grind =]
theorem threeLoopsEdgeSusceptibility_apply (k₀ : Fin 9 → Fin 9 → ℝ) (ρ₀ : Fin 9 → ℝ)
    (τ₀ : Fin 9 → Fin 9 → ℝ) (a b x y : Fin 9) :
    threeLoopsEdgeSusceptibility k₀ ρ₀ τ₀ a b x y =
      k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y) := rfl

end Definitions

/-! ### 2. Nonnegativity, Irreducibility, and Stationarity -/

section WellPosedness

theorem threeLoopsRate_hasNonnegOffDiag : HasNonnegOffDiag threeLoopsRate := by
  intro u v _
  fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsRateNo12_hasNonnegOffDiag : HasNonnegOffDiag threeLoopsRateNo12 := by
  intro u v _
  fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsRateNo89_hasNonnegOffDiag : HasNonnegOffDiag threeLoopsRateNo89 := by
  intro u v _
  fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsRateNo12No89_hasNonnegOffDiag : HasNonnegOffDiag threeLoopsRateNo12No89 := by
  intro u v _
  fin_cases u <;> fin_cases v <;> simp

private lemma threeLoopsRateNo12No89_step {u v : Fin 9}
    (h : 0 < threeLoopsRateNo12No89 u v) :
    Relation.ReflTransGen (fun a b ↦ 0 < threeLoopsRateNo12No89 a b) u v :=
  .single h

theorem threeLoopsRateNo12No89_isIrreducibleRate :
    IsIrreducibleRate threeLoopsRateNo12No89 := by
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  have hto3 : ∀ z : Fin 9,
      Relation.ReflTransGen (fun a b ↦ 0 < threeLoopsRateNo12No89 a b) z 3 := by
    intro z
    have h02 : 0 < threeLoopsRateNo12No89 0 2 := by simp
    have h12 : 0 < threeLoopsRateNo12No89 1 2 := by simp
    have h23 : 0 < threeLoopsRateNo12No89 2 3 := by simp
    have h43 : 0 < threeLoopsRateNo12No89 4 3 := by simp
    have h53 : 0 < threeLoopsRateNo12No89 5 3 := by simp
    have h65 : 0 < threeLoopsRateNo12No89 6 5 := by simp
    have h76 : 0 < threeLoopsRateNo12No89 7 6 := by simp
    have h86 : 0 < threeLoopsRateNo12No89 8 6 := by simp
    fin_cases z
    · exact (threeLoopsRateNo12No89_step h02).trans (threeLoopsRateNo12No89_step h23)
    · exact (threeLoopsRateNo12No89_step h12).trans (threeLoopsRateNo12No89_step h23)
    · exact threeLoopsRateNo12No89_step h23
    · exact .refl
    · exact threeLoopsRateNo12No89_step h43
    · exact threeLoopsRateNo12No89_step h53
    · exact (threeLoopsRateNo12No89_step h65).trans (threeLoopsRateNo12No89_step h53)
    · exact (threeLoopsRateNo12No89_step h76).trans
        ((threeLoopsRateNo12No89_step h65).trans (threeLoopsRateNo12No89_step h53))
    · exact (threeLoopsRateNo12No89_step h86).trans
        ((threeLoopsRateNo12No89_step h65).trans (threeLoopsRateNo12No89_step h53))
  have hfrom3 : ∀ z : Fin 9,
      Relation.ReflTransGen (fun a b ↦ 0 < threeLoopsRateNo12No89 a b) 3 z := by
    intro z
    have h32 : 0 < threeLoopsRateNo12No89 3 2 := by simp
    have h20 : 0 < threeLoopsRateNo12No89 2 0 := by simp
    have h21 : 0 < threeLoopsRateNo12No89 2 1 := by simp
    have h34 : 0 < threeLoopsRateNo12No89 3 4 := by simp
    have h35 : 0 < threeLoopsRateNo12No89 3 5 := by simp
    have h56 : 0 < threeLoopsRateNo12No89 5 6 := by simp
    have h67 : 0 < threeLoopsRateNo12No89 6 7 := by simp
    have h68 : 0 < threeLoopsRateNo12No89 6 8 := by simp
    fin_cases z
    · exact (threeLoopsRateNo12No89_step h32).trans (threeLoopsRateNo12No89_step h20)
    · exact (threeLoopsRateNo12No89_step h32).trans (threeLoopsRateNo12No89_step h21)
    · exact threeLoopsRateNo12No89_step h32
    · exact .refl
    · exact threeLoopsRateNo12No89_step h34
    · exact threeLoopsRateNo12No89_step h35
    · exact (threeLoopsRateNo12No89_step h35).trans (threeLoopsRateNo12No89_step h56)
    · exact (threeLoopsRateNo12No89_step h35).trans
        ((threeLoopsRateNo12No89_step h56).trans (threeLoopsRateNo12No89_step h67))
    · exact (threeLoopsRateNo12No89_step h35).trans
        ((threeLoopsRateNo12No89_step h56).trans (threeLoopsRateNo12No89_step h68))
  exact (hto3 x).trans (hfrom3 y)

theorem threeLoopsRateNo12_isIrreducibleRate : IsIrreducibleRate threeLoopsRateNo12 :=
  threeLoopsRateNo12No89_isIrreducibleRate.mono fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsRateNo89_isIrreducibleRate : IsIrreducibleRate threeLoopsRateNo89 :=
  threeLoopsRateNo12No89_isIrreducibleRate.mono fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsRate_isIrreducibleRate : IsIrreducibleRate threeLoopsRate :=
  threeLoopsRateNo12No89_isIrreducibleRate.mono fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp

theorem threeLoopsStationary_isStationaryDist :
    IsStationaryDist threeLoopsRate threeLoopsStationary := by
  refine ⟨fun x ↦ by simp, ?_, fun x ↦ ?_⟩
  · simp
  · simp only [forwardGenerator_apply, Fin.sum_univ_succ]
    fin_cases x <;> simp

theorem threeLoopsStationaryNo12_isStationaryDist :
    IsStationaryDist threeLoopsRateNo12 threeLoopsStationaryNo12 := by
  refine ⟨fun x ↦ by fin_cases x <;> simp, ?_, fun x ↦ ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · simp only [forwardGenerator_apply, Fin.sum_univ_succ]
    fin_cases x <;> simp <;> norm_num

theorem threeLoopsStationaryNo89_isStationaryDist :
    IsStationaryDist threeLoopsRateNo89 threeLoopsStationaryNo89 := by
  refine ⟨fun x ↦ by fin_cases x <;> simp, ?_, fun x ↦ ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · simp only [forwardGenerator_apply, Fin.sum_univ_succ]
    fin_cases x <;> simp <;> norm_num

theorem threeLoopsStationaryNo12No89_isStationaryDist :
    IsStationaryDist threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 := by
  refine ⟨fun x ↦ by fin_cases x <;> simp, ?_, fun x ↦ ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · simp only [forwardGenerator_apply, Fin.sum_univ_succ]
    fin_cases x <;> simp <;> norm_num

end WellPosedness

/-! ### 3. Exact Currents, Susceptibilities, and Nonadditivity -/

section CurrentsAndSusceptibility

/-- Steady current over edge `(4,6)` (`(3,5)` in `Fin 9`) in $G$: $j(4,6) = 1/9$. -/
theorem threeLoops_current_46 :
    totalCurrent threeLoopsRate threeLoopsStationary 3 5 = 1 / 9 := by
  simp only [totalCurrent_apply, threeLoopsRate_apply, threeLoopsStationary_apply]
  norm_num

/-- Steady current over edge `(1,2)` (`(0,1)` in `Fin 9`) in $G$: $j(1,2) = 1/9$. -/
theorem threeLoops_current_12 :
    totalCurrent threeLoopsRate threeLoopsStationary 0 1 = 1 / 9 := by
  simp only [totalCurrent_apply, threeLoopsRate_apply, threeLoopsStationary_apply]
  norm_num

/-- Steady current over edge `(8,9)` (`(7,8)` in `Fin 9`) in $G$: $j(8,9) = 1/9$. -/
theorem threeLoops_current_89 :
    totalCurrent threeLoopsRate threeLoopsStationary 7 8 = 1 / 9 := by
  simp only [totalCurrent_apply, threeLoopsRate_apply, threeLoopsStationary_apply]
  norm_num

private lemma mfpt_diff_01_of_removed_12 {k₀ : Fin 9 → Fin 9 → ℝ} {τ₀ : Fin 9 → Fin 9 → ℝ}
    (hk0 : ∀ y : Fin 9, k₀ 0 y = if y = 2 then 1 else 0)
    (hk1 : ∀ y : Fin 9, k₀ 1 y = if y = 2 then 2 else 0)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) {x : Fin 9} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    τ₀ 0 x - τ₀ 1 x = 1 / 2 := by
  have hgen0 : jumpGenerator k₀ (fun u ↦ τ₀ u x) 0 = -1 := hτ₀.offDiag hx0.symm
  have hgen1 : jumpGenerator k₀ (fun u ↦ τ₀ u x) 1 = -1 := hτ₀.offDiag hx1.symm
  simp only [jumpGenerator_apply, hk0, hk1, Fin.sum_univ_succ] at hgen0 hgen1
  norm_num at hgen0 hgen1
  linarith

private lemma mfpt_diff_78_of_removed_89 {k₀ : Fin 9 → Fin 9 → ℝ} {τ₀ : Fin 9 → Fin 9 → ℝ}
    (hk7 : ∀ y : Fin 9, k₀ 7 y = if y = 6 then 1 else 0)
    (hk8 : ∀ y : Fin 9, k₀ 8 y = if y = 6 then 2 else 0)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) {x : Fin 9} (hx7 : x ≠ 7) (hx8 : x ≠ 8) :
    τ₀ 7 x - τ₀ 8 x = 1 / 2 := by
  have hgen7 : jumpGenerator k₀ (fun u ↦ τ₀ u x) 7 = -1 := hτ₀.offDiag hx7.symm
  have hgen8 : jumpGenerator k₀ (fun u ↦ τ₀ u x) 8 = -1 := hτ₀.offDiag hx8.symm
  simp only [jumpGenerator_apply, hk7, hk8, Fin.sum_univ_succ] at hgen7 hgen8
  norm_num at hgen7 hgen8
  linarith

/-- Unperturbed current over `(4,6)` in $G^0_1$: $j^0_1(4,6) = 2/19$. -/
theorem threeLoopsNo12_current_46 :
    totalCurrent threeLoopsRateNo12 threeLoopsStationaryNo12 3 5 = 2 / 19 := by
  simp only [totalCurrent_apply, threeLoopsRateNo12_apply, threeLoopsRate_apply,
    threeLoopsStationaryNo12_apply]
  norm_num

/-- Susceptibility $\lambda^0_1(12, (4,6)) = 1/19$ for $G^0_1$. -/
theorem threeLoopsNo12_susceptibility_12_46 {τ₁ : Fin 9 → Fin 9 → ℝ}
    (hτ₁ : IsMeanFirstPassageTime threeLoopsRateNo12 τ₁) :
    threeLoopsEdgeSusceptibility threeLoopsRateNo12 threeLoopsStationaryNo12 τ₁ 0 1 3 5 =
      1 / 19 := by
  have hk0 : ∀ y : Fin 9, threeLoopsRateNo12 0 y = if y = 2 then 1 else 0 := by
    intro y; fin_cases y <;> simp
  have hk1 : ∀ y : Fin 9, threeLoopsRateNo12 1 y = if y = 2 then 2 else 0 := by
    intro y; fin_cases y <;> simp
  have hd3 : τ₁ 0 3 - τ₁ 1 3 = 1 / 2 :=
    mfpt_diff_01_of_removed_12 hk0 hk1 hτ₁ (by decide) (by decide)
  have hd5 : τ₁ 0 5 - τ₁ 1 5 = 1 / 2 :=
    mfpt_diff_01_of_removed_12 hk0 hk1 hτ₁ (by decide) (by decide)
  simp only [threeLoopsEdgeSusceptibility_apply, threeLoopsRateNo12_apply, threeLoopsRate_apply,
    threeLoopsStationaryNo12_apply, hd3, hd5]
  norm_num

/-- First single-edge affine relation `\eqref{j1}`:
$j(4,6) = j^0_1(4,6) + \lambda^0_1(12, (4,6)) j(1,2) = \frac{2}{19} + \frac{1}{19} j(1,2)$. -/
theorem threeLoops_affine_j1 {τ₁ : Fin 9 → Fin 9 → ℝ}
    (hτ₁ : IsMeanFirstPassageTime threeLoopsRateNo12 τ₁) :
    totalCurrent threeLoopsRate threeLoopsStationary 3 5 =
      totalCurrent threeLoopsRateNo12 threeLoopsStationaryNo12 3 5 +
        threeLoopsEdgeSusceptibility threeLoopsRateNo12 threeLoopsStationaryNo12 τ₁ 0 1 3 5 *
          totalCurrent threeLoopsRate threeLoopsStationary 0 1 := by
  rw [threeLoops_current_46, threeLoopsNo12_current_46,
    threeLoopsNo12_susceptibility_12_46 hτ₁, threeLoops_current_12]
  norm_num

/-- Unperturbed current over `(4,6)` in $G^0_2$: $j^0_2(4,6) = 2/19$. -/
theorem threeLoopsNo89_current_46 :
    totalCurrent threeLoopsRateNo89 threeLoopsStationaryNo89 3 5 = 2 / 19 := by
  simp only [totalCurrent_apply, threeLoopsRateNo89_apply, threeLoopsRate_apply,
    threeLoopsStationaryNo89_apply]
  norm_num

/-- Susceptibility $\lambda^0_2(89, (4,6)) = 1/19$ for $G^0_2$. -/
theorem threeLoopsNo89_susceptibility_89_46 {τ₂ : Fin 9 → Fin 9 → ℝ}
    (hτ₂ : IsMeanFirstPassageTime threeLoopsRateNo89 τ₂) :
    threeLoopsEdgeSusceptibility threeLoopsRateNo89 threeLoopsStationaryNo89 τ₂ 7 8 3 5 =
      1 / 19 := by
  have hk7 : ∀ y : Fin 9, threeLoopsRateNo89 7 y = if y = 6 then 1 else 0 := by
    intro y; fin_cases y <;> simp
  have hk8 : ∀ y : Fin 9, threeLoopsRateNo89 8 y = if y = 6 then 2 else 0 := by
    intro y; fin_cases y <;> simp
  have hd3 : τ₂ 7 3 - τ₂ 8 3 = 1 / 2 :=
    mfpt_diff_78_of_removed_89 hk7 hk8 hτ₂ (by decide) (by decide)
  have hd5 : τ₂ 7 5 - τ₂ 8 5 = 1 / 2 :=
    mfpt_diff_78_of_removed_89 hk7 hk8 hτ₂ (by decide) (by decide)
  simp only [threeLoopsEdgeSusceptibility_apply, threeLoopsRateNo89_apply, threeLoopsRate_apply,
    threeLoopsStationaryNo89_apply, hd3, hd5]
  norm_num

/-- Second single-edge affine relation `\eqref{j2}`:
$j(4,6) = j^0_2(4,6) + \lambda^0_2(89, (4,6)) j(8,9) = \frac{2}{19} + \frac{1}{19} j(8,9)$. -/
theorem threeLoops_affine_j2 {τ₂ : Fin 9 → Fin 9 → ℝ}
    (hτ₂ : IsMeanFirstPassageTime threeLoopsRateNo89 τ₂) :
    totalCurrent threeLoopsRate threeLoopsStationary 3 5 =
      totalCurrent threeLoopsRateNo89 threeLoopsStationaryNo89 3 5 +
        threeLoopsEdgeSusceptibility threeLoopsRateNo89 threeLoopsStationaryNo89 τ₂ 7 8 3 5 *
          totalCurrent threeLoopsRate threeLoopsStationary 7 8 := by
  rw [threeLoops_current_46, threeLoopsNo89_current_46,
    threeLoopsNo89_susceptibility_89_46 hτ₂, threeLoops_current_89]
  norm_num

/-- Unperturbed current over `(4,6)` in $G^0_3$: $j^0_3(4,6) = 1/10$. -/
theorem threeLoopsNo12No89_current_46 :
    totalCurrent threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 3 5 = 1 / 10 := by
  simp only [totalCurrent_apply, threeLoopsRateNo12No89_apply, threeLoopsRate_apply,
    threeLoopsStationaryNo12No89_apply]
  norm_num

/-- Multi-edge susceptibility $\lambda^0_3(12, (4,6)) = 1/20$ for $G^0_3$. -/
theorem threeLoopsNo12No89_susceptibility_12_46 {τ₃ : Fin 9 → Fin 9 → ℝ}
    (hτ₃ : IsMeanFirstPassageTime threeLoopsRateNo12No89 τ₃) :
    threeLoopsEdgeSusceptibility threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 τ₃ 0 1 3 5 =
      1 / 20 := by
  have hk0 : ∀ y : Fin 9, threeLoopsRateNo12No89 0 y = if y = 2 then 1 else 0 := by
    intro y; fin_cases y <;> simp
  have hk1 : ∀ y : Fin 9, threeLoopsRateNo12No89 1 y = if y = 2 then 2 else 0 := by
    intro y; fin_cases y <;> simp
  have hd3 : τ₃ 0 3 - τ₃ 1 3 = 1 / 2 :=
    mfpt_diff_01_of_removed_12 hk0 hk1 hτ₃ (by decide) (by decide)
  have hd5 : τ₃ 0 5 - τ₃ 1 5 = 1 / 2 :=
    mfpt_diff_01_of_removed_12 hk0 hk1 hτ₃ (by decide) (by decide)
  simp only [threeLoopsEdgeSusceptibility_apply, threeLoopsRateNo12No89_apply,
    threeLoopsRate_apply, threeLoopsStationaryNo12No89_apply, hd3, hd5]
  norm_num

/-- Multi-edge susceptibility $\lambda^0_3(89, (4,6)) = 1/20$ for $G^0_3$. -/
theorem threeLoopsNo12No89_susceptibility_89_46 {τ₃ : Fin 9 → Fin 9 → ℝ}
    (hτ₃ : IsMeanFirstPassageTime threeLoopsRateNo12No89 τ₃) :
    threeLoopsEdgeSusceptibility threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 τ₃ 7 8 3 5 =
      1 / 20 := by
  have hk7 : ∀ y : Fin 9, threeLoopsRateNo12No89 7 y = if y = 6 then 1 else 0 := by
    intro y; fin_cases y <;> simp
  have hk8 : ∀ y : Fin 9, threeLoopsRateNo12No89 8 y = if y = 6 then 2 else 0 := by
    intro y; fin_cases y <;> simp
  have hd3 : τ₃ 7 3 - τ₃ 8 3 = 1 / 2 :=
    mfpt_diff_78_of_removed_89 hk7 hk8 hτ₃ (by decide) (by decide)
  have hd5 : τ₃ 7 5 - τ₃ 8 5 = 1 / 2 :=
    mfpt_diff_78_of_removed_89 hk7 hk8 hτ₃ (by decide) (by decide)
  simp only [threeLoopsEdgeSusceptibility_apply, threeLoopsRateNo12No89_apply,
    threeLoopsRate_apply, threeLoopsStationaryNo12No89_apply, hd3, hd5]
  norm_num

/-- Multi-edge affine relation `\eqref{j3}`:
$j(4,6) = j^0_3(4,6) + \lambda^0_3(12, (4,6)) j(1,2) + \lambda^0_3(89, (4,6)) j(8,9)
= \frac{1}{10} + \frac{1}{20} j(1,2) + \frac{1}{20} j(8,9)$. -/
theorem threeLoops_affine_j3 {τ₃ : Fin 9 → Fin 9 → ℝ}
    (hτ₃ : IsMeanFirstPassageTime threeLoopsRateNo12No89 τ₃) :
    totalCurrent threeLoopsRate threeLoopsStationary 3 5 =
      totalCurrent threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 3 5 +
        threeLoopsEdgeSusceptibility threeLoopsRateNo12No89 threeLoopsStationaryNo12No89
          τ₃ 0 1 3 5 * totalCurrent threeLoopsRate threeLoopsStationary 0 1 +
        threeLoopsEdgeSusceptibility threeLoopsRateNo12No89 threeLoopsStationaryNo12No89
          τ₃ 7 8 3 5 * totalCurrent threeLoopsRate threeLoopsStationary 7 8 := by
  rw [threeLoops_current_46, threeLoopsNo12No89_current_46,
    threeLoopsNo12No89_susceptibility_12_46 hτ₃,
    threeLoopsNo12No89_susceptibility_89_46 hτ₃,
    threeLoops_current_12, threeLoops_current_89]
  norm_num

/-- Nonadditivity of the current-current affine relationship in Example 5.1: the joint two-edge
affine expression `\eqref{j3}` does not equal the sum of the two single-edge affine expressions
`\eqref{j1}` and `\eqref{j2}`. -/
theorem threeLoops_nonadditivity :
    totalCurrent threeLoopsRateNo12No89 threeLoopsStationaryNo12No89 3 5 +
        (1 / 20 : ℝ) * totalCurrent threeLoopsRate threeLoopsStationary 0 1 +
        (1 / 20 : ℝ) * totalCurrent threeLoopsRate threeLoopsStationary 7 8 ≠
      (totalCurrent threeLoopsRateNo12 threeLoopsStationaryNo12 3 5 +
          (1 / 19 : ℝ) * totalCurrent threeLoopsRate threeLoopsStationary 0 1) +
        (totalCurrent threeLoopsRateNo89 threeLoopsStationaryNo89 3 5 +
          (1 / 19 : ℝ) * totalCurrent threeLoopsRate threeLoopsStationary 7 8) := by
  rw [threeLoopsNo12No89_current_46, threeLoopsNo12_current_46, threeLoopsNo89_current_46,
    threeLoops_current_12, threeLoops_current_89]
  norm_num

end CurrentsAndSusceptibility

end

end Papers.arxiv_2412_05019
