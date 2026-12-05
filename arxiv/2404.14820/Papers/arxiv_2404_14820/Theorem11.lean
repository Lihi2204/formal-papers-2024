module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.Continuity
public import Papers.arxiv_2404_14820.MonotonicityAndInvariance
public import Papers.arxiv_2404_14820.Preliminary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Natural-Extension Convergence and Theorem 11 Disproof

Formalizes the perturbation cone `\mathscr{E}(x, y)` and Theorem 11 convergence/refutation
results of Section 4 (`\label{Theorem11}`, `manuscript_0419.tex:644-685, 1471-1552`) of Hori
and Sekitani (`arXiv:2404.14820`):

- `mathscrE`: perturbation cone `\mathscr{E}(x, y)` (`\epsilon^-_i = 0` on `I(x)`, `> 0` off
  `I(x)`, and symmetrically for `y`).
- `posDomain_nonempty_of_isPosVec` and `nhdsWithin_posDomain_neBot`: non-vacuity showing
  `𝓝[posDomain X Y P Q] (x, y)` is `NeBot` at every `nonnegNzDomain` point whenever `posDomain`
  is nonempty (in particular whenever any observed DMU is strictly positive).
- `theorem11_tendsto_posDomain`: natural-extension convergence over `posDomain` to every point of
  `nonnegNzDomain`.
- Repaired Theorem 11 limits along `\mathscr{E}(x, y)`: restricted to `(x + ε⁻, y + ε⁺) ∈ T`
  (with explicit non-vacuity witness `table1_frontier_pt_repaired_mathscrE_neBot`), off the strong
  frontier `∂^s(T)`, and for input-only zero patterns (`IsPosVec y`).
- `not_tendsto_theorem11_unrestricted`: disproof showing that on `(0, 9/8, 1, 0) ∈ ∂^s(T)`,
  arbitrarily small perturbations `(ε⁻, ε⁺) ∈ \mathscr{E}(x, y)` leave the PPS `T`, refuting the
  literal unrestricted limit in `\eqref{FSnat}`–`\eqref{FBnat}`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2404_14820

section PerturbationCone

/-- Perturbation set `\mathscr{E}(x, y)` (`manuscript_0419.tex:649-655`): coordinates in the
positive supports `I(x)` and `I(y)` are held at `0`, while zero coordinates are perturbed strictly
positively. -/
@[expose] noncomputable def mathscrE {m s : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {eps | (∀ i ∈ supportIdx x, eps.1 i = 0) ∧ (∀ i ∉ supportIdx x, 0 < eps.1 i) ∧
    (∀ r ∈ supportIdx y, eps.2 r = 0) ∧ (∀ r ∉ supportIdx y, 0 < eps.2 r)}

lemma mathscrE_def {m s : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ) :
    mathscrE x y =
      {eps | (∀ i ∈ supportIdx x, eps.1 i = 0) ∧ (∀ i ∉ supportIdx x, 0 < eps.1 i) ∧
        (∀ r ∈ supportIdx y, eps.2 r = 0) ∧ (∀ r ∉ supportIdx y, 0 < eps.2 r)} := rfl

@[simp]
lemma mem_mathscrE_iff {m s : ℕ} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {eps : (Fin m → ℝ) × (Fin s → ℝ)} :
    eps ∈ mathscrE x y ↔
      (∀ i ∈ supportIdx x, eps.1 i = 0) ∧ (∀ i ∉ supportIdx x, 0 < eps.1 i) ∧
        (∀ r ∈ supportIdx y, eps.2 r = 0) ∧ (∀ r ∉ supportIdx y, 0 < eps.2 r) := .rfl

end PerturbationCone

section Theorem11AndDisproof

/-- Under at least one strictly positive observed DMU `(X j, Y j)`, `posDomain X Y P Q` is
nonempty. -/
lemma posDomain_nonempty_of_isPosVec {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hPos : ∃ j, IsPosVec (X j) ∧ IsPosVec (Y j)) :
    (posDomain X Y P Q).Nonempty := by
  obtain ⟨j, hjX, hjY⟩ := hPos
  exact ⟨(X j, Y j), dmu_mem_pps X Y P Q j, hjX, hjY⟩

/-- If `posDomain X Y P Q` is nonempty, every point of `nonnegNzDomain X Y P Q` lies in its
closure, so the limit filter `𝓝[posDomain X Y P Q] (x, y)` in `theorem11_tendsto_posDomain` is
non-degenerate (`NeBot`). -/
lemma nhdsWithin_posDomain_neBot {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hPos : (posDomain X Y P Q).Nonempty)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    (𝓝[posDomain X Y P Q] (x, y)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  obtain ⟨⟨x₀, y₀⟩, hx₀T, hx₀Pos, hy₀Pos⟩ := hPos
  intro ε hε
  let D : ℝ := dist (x, y) (x₀, y₀) + 1
  have hDPos : 0 < D := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  let t : ℝ := min 1 ((ε / 2) / D)
  have htPos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hε) hDPos)
  have htLe : t ≤ 1 := min_le_left _ _
  let xy' : (Fin m → ℝ) × (Fin s → ℝ) := ((1 - t) • x + t • x₀, (1 - t) • y + t • y₀)
  refine ⟨xy', ⟨?_, fun i ↦ ?_, fun r ↦ ?_⟩, ?_⟩
  · exact convex_pps X Y P Q hxy.1 hx₀T (sub_nonneg.mpr htLe) htPos.le (sub_add_cancel 1 t)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr htLe) (hxy.2.1 i))
      (mul_pos htPos (hx₀Pos i))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr htLe) (hxy.2.2.2.1 r))
      (mul_pos htPos (hy₀Pos r))
  · rw [Prod.dist_eq, max_lt_iff]
    have htD : t * D < ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hDPos.le).trans_lt
        (by rw [div_mul_cancel₀ _ hDPos.ne']; exact half_lt_self hε)
    constructor
    · rw [dist_pi_lt_iff hε]
      intro i
      have hEq : dist (x i) (xy'.1 i) = t * |x i - x₀ i| := by
        rw [Real.dist_eq]
        have hSub : x i - xy'.1 i = t * (x i - x₀ i) := by dsimp [xy']; ring
        rw [hSub, abs_mul, abs_of_pos htPos]
      have hLe : |x i - x₀ i| ≤ D := by
        calc |x i - x₀ i| = dist (x i) (x₀ i) := (Real.dist_eq _ _).symm
          _ ≤ dist x x₀ := dist_le_pi_dist x x₀ i
          _ ≤ dist (x, y) (x₀, y₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
          _ ≤ D := le_add_of_nonneg_right zero_le_one
      exact hEq ▸ (mul_le_mul_of_nonneg_left hLe htPos.le).trans_lt htD
    · rw [dist_pi_lt_iff hε]
      intro r
      have hEq : dist (y r) (xy'.2 r) = t * |y r - y₀ r| := by
        rw [Real.dist_eq]
        have hSub : y r - xy'.2 r = t * (y r - y₀ r) := by dsimp [xy']; ring
        rw [hSub, abs_mul, abs_of_pos htPos]
      have hLe : |y r - y₀ r| ≤ D := by
        calc |y r - y₀ r| = dist (y r) (y₀ r) := (Real.dist_eq _ _).symm
          _ ≤ dist y y₀ := dist_le_pi_dist y y₀ r
          _ ≤ dist (x, y) (x₀, y₀) := by rw [Prod.dist_eq]; exact le_max_right _ _
          _ ≤ D := le_add_of_nonneg_right zero_le_one
      exact hEq ▸ (mul_le_mul_of_nonneg_left hLe htPos.le).trans_lt htD

private lemma tendsto_posDomain_general {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {fPos fNat : (Fin m → ℝ) → (Fin s → ℝ) → ℝ}
    (hCont : ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ fNat xy.1 xy.2)
      (nonnegNzDomain X Y P Q))
    (hEq : ∀ xy ∈ posDomain X Y P Q, fPos xy.1 xy.2 = fNat xy.1 xy.2)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    Filter.Tendsto (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ fPos xy.1 xy.2)
      (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (fNat x y)) := by
  have h1 : Filter.Tendsto (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ fNat xy.1 xy.2)
      (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (fNat x y)) :=
    (hCont (x, y) hxy).mono_left (nhdsWithin_mono (x, y) (posDomain_subset_nonnegNzDomain X Y P Q))
  exact h1.congr' (eventually_mem_nhdsWithin.mono fun xy h ↦ (hEq xy h).symm)

/-- **Theorem 11 (positive-domain convergence)** (`\label{Theorem11}`,
`manuscript_0419.tex:646-680`): for every `(x, y) ∈ nonnegNzDomain`, `D^-`, `D^+`, `F_S`, `F_B`
converge along `𝓝[posDomain X Y P Q] (x, y)` to `D^{♮-}`, `D^{♮+}`, `F_S^♮`, `F_B^♮`. -/
theorem theorem11_tendsto_posDomain {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    Filter.Tendsto (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q xy.1 xy.2)
        (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (DNatMinus X Y P Q x y)) ∧
      Filter.Tendsto (fun xy ↦ DPlus X Y P Q xy.1 xy.2)
        (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (DNatPlus X Y P Q x y)) ∧
      Filter.Tendsto (fun xy ↦ F_S X Y P Q xy.1 xy.2)
        (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (F_SNat X Y P Q x y)) ∧
      Filter.Tendsto (fun xy ↦ F_B X Y P Q xy.1 xy.2)
        (𝓝[posDomain X Y P Q] (x, y)) (𝓝 (F_BNat X Y P Q x y)) :=
  ⟨tendsto_posDomain_general (continuousOn_DNatMinus hX hV hVne hU)
      (fun xy h ↦ DMinus_eq_DNatMinus_of_pos X Y P Q xy.2 h.2.1) hxy,
    tendsto_posDomain_general (continuousOn_DNatPlus hX hV hVne hU)
      (fun xy h ↦ DPlus_eq_DNatPlus_of_pos X Y P Q xy.1 h.2.2) hxy,
    tendsto_posDomain_general (continuousOn_F_SNat hX hV hVne hU)
      (fun _ h ↦ F_S_eq_F_SNat_of_pos X Y P Q h.2.1 h.2.2) hxy,
    tendsto_posDomain_general (continuousOn_F_BNat hX hV hVne hU)
      (fun _ h ↦ F_B_eq_F_BNat_of_pos X Y P Q h.2.1 h.2.2) hxy⟩

private lemma shift_mem_posDomain_of_mem_mathscrE {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hx : IsNonnegVec x) (hy : IsNonnegVec y)
    {eps : (Fin m → ℝ) × (Fin s → ℝ)} (heps : eps ∈ mathscrE x y)
    (hT : (x + eps.1, y + eps.2) ∈ pps X Y P Q) :
    (x + eps.1, y + eps.2) ∈ posDomain X Y P Q := by
  refine ⟨hT, fun i ↦ ?_, fun r ↦ ?_⟩
  · change 0 < x i + eps.1 i
    by_cases hi : i ∈ supportIdx x
    · have := heps.1 i hi; linarith [mem_supportIdx_iff.mp hi]
    · exact add_pos_of_nonneg_of_pos (hx i) (heps.2.1 i hi)
  · change 0 < y r + eps.2 r
    by_cases hr : r ∈ supportIdx y
    · have := heps.2.2.1 r hr; linarith [mem_supportIdx_iff.mp hr]
    · exact add_pos_of_nonneg_of_pos (hy r) (heps.2.2.2 r hr)

private lemma tendsto_shift_nhdsWithin {m s : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ)
    (A : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ (x + eps.1, y + eps.2))
      (𝓝[A] (0, 0)) (𝓝 (x, y)) := by
  have hCont : Continuous fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ (x + eps.1, y + eps.2) :=
    (continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)
  have hT := (hCont.continuousAt (x := (0, 0))).tendsto
  dsimp only at hT
  simp only [add_zero] at hT
  exact hT.mono_left (nhdsWithin_le_nhds (s := A))

private lemma tendsto_comp_shift {m s : ℕ}
    (fPos : (Fin m → ℝ) → (Fin s → ℝ) → ℝ)
    (l : Filter ((Fin m → ℝ) × (Fin s → ℝ)))
    (S : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    {x : Fin m → ℝ} {y : Fin s → ℝ} {val : ℝ}
    (hF : Filter.Tendsto (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ fPos xy.1 xy.2)
      (𝓝[S] (x, y)) (𝓝 val))
    (hShift : Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ (x + eps.1, y + eps.2))
      l (𝓝[S] (x, y))) :
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ fPos (x + eps.1) (y + eps.2))
      l (𝓝 val) :=
  hF.comp hShift

private lemma theorem11_tendsto_of_shift {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q)
    {l : Filter ((Fin m → ℝ) × (Fin s → ℝ))}
    (hShift : Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ (x + eps.1, y + eps.2))
      l (𝓝[posDomain X Y P Q] (x, y))) :
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q (x + eps.1) (y + eps.2))
        l (𝓝 (DNatMinus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ DPlus X Y P Q (x + eps.1) (y + eps.2))
        l (𝓝 (DNatPlus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_S X Y P Q (x + eps.1) (y + eps.2))
        l (𝓝 (F_SNat X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_B X Y P Q (x + eps.1) (y + eps.2))
        l (𝓝 (F_BNat X Y P Q x y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem11_tendsto_posDomain hX hV hVne hU hxy
  exact ⟨tendsto_comp_shift (DMinus X Y P Q) _ _ h1 hShift,
    tendsto_comp_shift (DPlus X Y P Q) _ _ h2 hShift,
    tendsto_comp_shift (F_S X Y P Q) _ _ h3 hShift,
    tendsto_comp_shift (F_B X Y P Q) _ _ h4 hShift⟩

/-- **Theorem 11 (repaired `\mathscr{E}(x, y) ∩ T` perturbation limit)** (`\label{Theorem11}`,
`manuscript_0419.tex:646-680`): when perturbations in `\mathscr{E}(x, y)` are restricted to
keep `(x + ε⁻, y + ε⁺) ∈ T`, all four limits (`D^-`, `D^+`, `F_S`, `F_B`) hold on
`nonnegNzDomain`. -/
theorem theorem11_repaired_pps_mathscrE {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    let E_T : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
      {eps ∈ mathscrE x y | (x + eps.1, y + eps.2) ∈ pps X Y P Q}
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[E_T] (0, 0)) (𝓝 (DNatMinus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ DPlus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[E_T] (0, 0)) (𝓝 (DNatPlus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_S X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[E_T] (0, 0)) (𝓝 (F_SNat X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_B X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[E_T] (0, 0)) (𝓝 (F_BNat X Y P Q x y)) := by
  intro E_T
  refine theorem11_tendsto_of_shift hX hV hVne hU hxy ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_shift_nhdsWithin x y E_T)
    (eventually_mem_nhdsWithin.mono fun eps ⟨heps, hT⟩ ↦
      shift_mem_posDomain_of_mem_mathscrE hxy.2.1 hxy.2.2.2.1 heps hT)

/-- **Theorem 11 (unrestricted `\mathscr{E}(x, y)` limit off `∂^s(T)`)**: for any
`(x, y) ∈ nonnegNzDomain \ ∂^s(T)`, small perturbations in `\mathscr{E}(x, y)` automatically remain
in `T` by `Lemma 3.ineff`, so the unrestricted `\mathscr{E}(x, y)` limits hold verbatim. -/
theorem theorem11_of_notMem_strongFrontier {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q)
    (hNotSF : (x, y) ∉ strongFrontier (pps X Y P Q)) :
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (DNatMinus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ DPlus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (DNatPlus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_S X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_SNat X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_B X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_BNat X Y P Q x y)) := by
  have hNotWF : (x, y) ∉ weakFrontier (pps X Y P Q) := fun hW ↦ by
    have hMem : (x, y) ∈ weakFrontier (pps X Y P Q) ∩ {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} :=
      ⟨hW, hxy.2.2.2.1, hxy.2.2.2.2⟩
    rw [← lemma3_ineff hX hV hU] at hMem
    exact hNotSF hMem.1
  have hWitness : ∃ xy' ∈ pps X Y P Q, (∀ i, xy'.1 i < x i) ∧ (∀ r, y r < xy'.2 r) := by
    by_contra hNone
    push Not at hNone
    refine hNotWF ⟨hxy.1, fun xy' hx' hy' hx'T ↦ ?_⟩
    obtain ⟨r₀, hr₀⟩ := hNone xy' hx'T hx'
    exact absurd (hy' r₀) (not_lt.mpr hr₀)
  obtain ⟨⟨x', y'⟩, hxy'T, hx'Lt, hy'Lt⟩ := hWitness
  have hEvPos : ∀ᶠ eps : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[mathscrE x y] (0, 0),
      (x + eps.1, y + eps.2) ∈ posDomain X Y P Q := by
    have hEvMem : ∀ᶠ eps in 𝓝[mathscrE x y] (0, 0), eps ∈ mathscrE x y := eventually_mem_nhdsWithin
    have hEvSmall : ∀ᶠ eps : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[mathscrE x y] (0, 0),
        ∀ r : Fin s, eps.2 r < y' r - y r := by
      rw [Filter.eventually_all]
      intro r
      exact (((continuous_apply r).comp continuous_snd).continuousWithinAt.eventually
        (Iio_mem_nhds (sub_pos.mpr (hy'Lt r))))
    filter_upwards [hEvMem, hEvSmall] with eps heps hSmall
    refine shift_mem_posDomain_of_mem_mathscrE hxy.2.1 hxy.2.2.2.1 heps ?_
    refine pps_mono hxy'T (fun i ↦ ?_) (fun r ↦ ?_)
    · by_cases hi : i ∈ supportIdx x
      · simp only [Pi.add_apply, heps.1 i hi, add_zero]; exact (hx'Lt i).le
      · simp only [Pi.add_apply]
        linarith [hx'Lt i, heps.2.1 i hi]
    · exact (by linarith [hSmall r] : y r + eps.2 r ≤ y' r)
  refine theorem11_tendsto_of_shift hX hV hVne hU hxy ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_shift_nhdsWithin x y (mathscrE x y)) hEvPos

/-- **Theorem 11 (unrestricted `\mathscr{E}(x, y)` limit when `y > 0`)**: when zeros occur only
in inputs (`IsPosVec y`), `\epsilon^+ = 0` on `\mathscr{E}(x, y)`, so `(x + ε⁻, y) ∈ T` by free
disposability and the literal `\mathscr{E}(x, y)` limits hold everywhere on `nonnegNzDomain`. -/
theorem theorem11_of_isPosVec_output {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (hyPos : IsPosVec y) :
    Filter.Tendsto (fun eps : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (DNatMinus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ DPlus X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (DNatPlus X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_S X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_SNat X Y P Q x y)) ∧
      Filter.Tendsto (fun eps ↦ F_B X Y P Q (x + eps.1) (y + eps.2))
        (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_BNat X Y P Q x y)) := by
  have hSy : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hyPos
  have hEvPos : ∀ᶠ eps : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[mathscrE x y] (0, 0),
      (x + eps.1, y + eps.2) ∈ posDomain X Y P Q := by
    refine eventually_mem_nhdsWithin.mono fun eps heps ↦ ?_
    refine shift_mem_posDomain_of_mem_mathscrE hxy.2.1 hxy.2.2.2.1 heps ?_
    refine pps_mono hxy.1 (fun i ↦ ?_) (fun r ↦ ?_)
    · by_cases hi : i ∈ supportIdx x
      · simp only [Pi.add_apply, heps.1 i hi, add_zero, le_refl]
      · simp only [Pi.add_apply]; linarith [heps.2.1 i hi]
    · have hr : r ∈ supportIdx y := by simp [hSy]
      simp only [Pi.add_apply, heps.2.2.1 r hr, add_zero, le_refl]
  refine theorem11_tendsto_of_shift hX hV hVne hU hxy ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_shift_nhdsWithin x y (mathscrE x y)) hEvPos

private lemma table1_frontier_coneDualValid :
    ConeDualValid table1X table1Y table1PQ table1PQ ![1, 1] ![9 / 8, 9 / 8] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r <;> norm_num,
    fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · fin_cases j <;> norm_num [table1X_def, table1Y_def, dotProduct, Fin.sum_univ_two]
  · fin_cases a <;> norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases b <;> norm_num [table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma table1_frontier_pt_mem_strongFrontier :
    ((![0, 9 / 8], ![1, 0]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      strongFrontier (pps table1X table1Y table1PQ table1PQ) := by
  have hMem : ((![0, 9 / 8], ![1, 0]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      pps table1X table1Y table1PQ table1PQ := by
    refine ⟨![0, 0, 1 / 8, 0, 0], ![1, 0], ![1 / 4, 0],
      fun j ↦ by fin_cases j <;> norm_num,
      fun a ↦ by fin_cases a <;> norm_num,
      fun b ↦ by fin_cases b <;> norm_num, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;>
        norm_num [table1X_def, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Fin.sum_univ_two]
    · fin_cases r <;>
        norm_num [table1Y_def, table1PQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Fin.sum_univ_two]
  let v : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![9 / 8, 9 / 8]
  have hCone := table1_frontier_coneDualValid
  have hEqVU : v ⬝ᵥ ![0, 9 / 8] = u ⬝ᵥ ![1, 0] := by
    norm_num [v, u, dotProduct, Fin.sum_univ_two]
  refine ⟨hMem, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  have hGe := coneDualValid_pps_le hCone hx'T
  have hvPos : IsPosVec v := fun i ↦ by fin_cases i <;> norm_num [v]
  have huPos : IsPosVec u := fun r ↦ by fin_cases r <;> norm_num [u]
  have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ ![0, 9 / 8] :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le
  have huLe : u ⬝ᵥ ![1, 0] ≤ u ⬝ᵥ y' :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le
  rcases hNe with hNex | hNey
  · have hex : ∃ i, x' i < (![0, 9 / 8] : Fin 2 → ℝ) i := by
      by_contra hAll; push Not at hAll
      exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hvLt : v ⬝ᵥ x' < v ⬝ᵥ ![0, 9 / 8] :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le)
        ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hi₀ (hvPos i₀)⟩
    linarith
  · have hex : ∃ r, (![1, 0] : Fin 2 → ℝ) r < y' r := by
      by_contra hAll; push Not at hAll
      exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
    obtain ⟨r₀, hr₀⟩ := hex
    have huLt : u ⬝ᵥ ![1, 0] < u ⬝ᵥ y' :=
      Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le)
        ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hr₀ (huPos r₀)⟩
    linarith

/-- Non-vacuity witness for `theorem11_repaired_pps_mathscrE` at the Table 1 boundary point
`((0, 9/8), (1, 0))`: perturbations `(9δ, 0, 0, 8δ)` (`0 < δ ≤ 1/24`) remain inside
`\mathscr{E}(x, y)` and keep `(x + ε⁻, y + ε⁺) ∈ T`, so `𝓝[E_T] (0, 0)` is `NeBot`. -/
theorem table1_frontier_pt_repaired_mathscrE_neBot :
    let E_T : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      {eps ∈ mathscrE (![0, 9 / 8] : Fin 2 → ℝ) ![1, 0] |
        ((![0, 9 / 8] : Fin 2 → ℝ) + eps.1, ![1, 0] + eps.2) ∈
          pps table1X table1Y table1PQ table1PQ}
    (𝓝[E_T] (0, 0)).NeBot := by
  intro E_T
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro d hd
  let δ : ℝ := min (1 / 24) (d / 18)
  have hδPos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδLe : δ ≤ 1 / 24 := min_le_left _ _
  have hδD : δ ≤ d / 18 := min_le_right _ _
  let eps : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![9 * δ, 0], ![0, 8 * δ])
  refine ⟨eps, ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩, ?_⟩
  · fin_cases i
    · exfalso; norm_num at hi
    · rfl
  · fin_cases i
    · dsimp [eps]; linarith
    · exfalso; apply hi; norm_num
  · fin_cases r
    · rfl
    · exfalso; norm_num at hr
  · fin_cases r
    · exfalso; apply hr; norm_num
    · dsimp [eps]; linarith
  · refine ⟨![0, 0, 1 / 8 + δ, 0, 0], ![1 - δ, 0], ![1 / 4 - 6 * δ, 0],
      fun j ↦ by (fin_cases j <;> norm_num); linarith,
      fun a ↦ by (fin_cases a <;> norm_num); linarith,
      fun b ↦ by (fin_cases b <;> norm_num); linarith, fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;>
        norm_num [eps, table1X_def, table1PQ_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Fin.sum_univ_two] <;> ring_nf <;> linarith
    · fin_cases r <;>
        norm_num [eps, table1Y_def, table1PQ_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Fin.sum_univ_two] <;> ring_nf <;> linarith
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hd).2 fun i ↦ ?_, (dist_pi_lt_iff hd).2 fun r ↦ ?_⟩
    · fin_cases i <;> simp [eps, Real.dist_eq, abs_of_nonneg, hδPos.le] <;> linarith
    · fin_cases r <;> simp [eps, Real.dist_eq, abs_of_nonneg, hδPos.le] <;> linarith

/-- Disproof of literal unrestricted Theorem 11 (`\label{Theorem11}`,
`manuscript_0419.tex:661-680, 1506`): under all standing Table 1 hypotheses
(`∀ j, X j > 0 ∧ Y j > 0`, `\eqref{Vcon}`, `VconNonempty`, `\eqref{Ucon}`), at the frontier
boundary point `(0, 9/8, 1, 0) ∈ ∂^s(T) ∩ nonnegNzDomain`, perturbations
`(t^2, 0, 0, t) ∈ \mathscr{E}(x, y)` for `0 < t ≤ 1/2` leave the PPS `T` altogether (arbitrarily
close to `(0, 0)`), so `F_S` and `F_B` are infeasible (`∉ pps`) on those perturbations and cannot
converge along `𝓝[\mathscr{E}] 0` to `F_S^♮(x, y) = F_B^♮(x, y) = 1`. -/
theorem not_tendsto_theorem11_unrestricted :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
      (x : Fin m → ℝ) (y : Fin s → ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q ∧
      (x, y) ∈ nonnegNzDomain X Y P Q ∧
      F_SNat X Y P Q x y = 1 ∧ F_BNat X Y P Q x y = 1 ∧
      (∀ d > 0, ∃ eps ∈ mathscrE x y, dist eps (0, 0) < d ∧
        (x + eps.1, y + eps.2) ∉ pps X Y P Q) ∧
      ¬ Filter.Tendsto (fun eps ↦ F_S X Y P Q (x + eps.1) (y + eps.2))
          (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_SNat X Y P Q x y)) ∧
      ¬ Filter.Tendsto (fun eps ↦ F_B X Y P Q (x + eps.1) (y + eps.2))
          (𝓝[mathscrE x y] (0, 0)) (𝓝 (F_BNat X Y P Q x y)) := by
  have hXPos : ∀ j, IsPosVec (table1X j) ∧ IsPosVec (table1Y j) := fun j ↦
    ⟨table1X_pos j, table1Y_pos j⟩
  have hSF := table1_frontier_pt_mem_strongFrontier
  have hxNonneg : IsNonnegVec (![0, 9 / 8] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
  have hxNe : (![0, 9 / 8] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  have hyNonneg : IsNonnegVec (![1, 0] : Fin 2 → ℝ) := fun r ↦ by fin_cases r <;> norm_num
  have hyNe : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hDom : ((![0, 9 / 8], ![1, 0]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      nonnegNzDomain table1X table1Y table1PQ table1PQ :=
    ⟨hSF.1, hxNonneg, hxNe, hyNonneg, hyNe⟩
  have hInd := theorem10_indication (Y := table1Y) (fun j ↦ (hXPos j).1) table1PQ_satisfiesVcon
    table1PQ_satisfiesVconNonempty table1PQ_satisfiesUcon
  have hFS1 : F_SNat table1X table1Y table1PQ table1PQ ![0, 9 / 8] ![1, 0] = 1 :=
    (hInd.1 _ hDom).mpr hSF
  have hFB1 : F_BNat table1X table1Y table1PQ table1PQ ![0, 9 / 8] ![1, 0] = 1 :=
    (hInd.2 _ hDom).mpr hSF
  let v : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![9 / 8, 9 / 8]
  have hCone := table1_frontier_coneDualValid
  have hPertBad : ∀ d > 0, ∃ eps ∈ mathscrE (![0, 9 / 8] : Fin 2 → ℝ) ![1, 0],
      dist eps (0, 0) < d ∧
      ((![0, 9 / 8] : Fin 2 → ℝ) + eps.1, ![1, 0] + eps.2) ∉
        pps table1X table1Y table1PQ table1PQ ∧
      F_S table1X table1Y table1PQ table1PQ (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) = 0 ∧
      F_B table1X table1Y table1PQ table1PQ (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) = 0 := by
    intro d hd
    let t : ℝ := min (1 / 2) (d / 2)
    have htPos : 0 < t := lt_min (by norm_num) (half_pos hd)
    have htHalf : t ≤ 1 / 2 := min_le_left _ _
    have htD : t < d := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)
    let eps : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![t ^ 2, 0], ![0, t])
    have hepsMem : eps ∈ mathscrE (![0, 9 / 8] : Fin 2 → ℝ) ![1, 0] := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · fin_cases i
        · exfalso; norm_num at hi
        · rfl
      · fin_cases i
        · exact sq_pos_of_pos htPos
        · exfalso; apply hi; norm_num
      · fin_cases r
        · rfl
        · exfalso; norm_num at hr
      · fin_cases r
        · exfalso; apply hr; norm_num
        · exact htPos
    have hepsDist : dist eps (0, 0) < d := by
      have h1 : dist (![t ^ 2, 0] : Fin 2 → ℝ) 0 ≤ t := by
        rw [dist_pi_le_iff htPos.le]
        intro i; fin_cases i <;> dsimp <;> rw [Real.dist_eq, sub_zero]
        · rw [abs_of_pos (sq_pos_of_pos htPos)]; nlinarith
        · rw [abs_zero]; exact htPos.le
      have h2 : dist (![0, t] : Fin 2 → ℝ) 0 ≤ t := by
        rw [dist_pi_le_iff htPos.le]
        intro r; fin_cases r <;> dsimp <;> rw [Real.dist_eq, sub_zero]
        · rw [abs_zero]; exact htPos.le
        · rw [abs_of_pos htPos]
      have hProd : dist eps (0, 0) ≤ t := max_le h1 h2
      exact lt_of_le_of_lt hProd htD
    have hNotT : ((![0, 9 / 8] : Fin 2 → ℝ) + eps.1, ![1, 0] + eps.2) ∉
        pps table1X table1Y table1PQ table1PQ := by
      intro hMemT
      have hLe := coneDualValid_pps_le hCone hMemT
      have hVdot : v ⬝ᵥ (![0, 9 / 8] + eps.1) = t ^ 2 + 9 / 8 := by
        simp only [eps, v, dotProduct, Fin.sum_univ_two, Pi.add_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hUdot : u ⬝ᵥ (![1, 0] + eps.2) = 9 / 8 + 9 / 8 * t := by
        simp only [eps, u, dotProduct, Fin.sum_univ_two, Pi.add_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hVdot, hUdot] at hLe
      nlinarith
    have hFS0 :
        F_S table1X table1Y table1PQ table1PQ (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) = 0 := by
      rw [F_S_def]
      have hEmp : {val : ℝ | ∃ dM dP,
          FrontierSlackFeasible table1X table1Y table1PQ table1PQ
            (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) dM dP ∧
          val = gMinus (![0, 9 / 8] + eps.1) dM * gPlus (![1, 0] + eps.2) dP} = ∅ := by
        ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨dM, dP, ⟨hdM, hdP, hFront⟩, _⟩
        exact hNotT (pps_mono hFront.1 (fun i ↦ by simp only [Pi.sub_apply]; linarith [hdM i])
          (fun r ↦ by simp only [Pi.add_apply]; linarith [hdP r]))
      rw [hEmp, Real.sSup_empty]
    have hFB0 :
        F_B table1X table1Y table1PQ table1PQ (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) = 0 := by
      rw [F_B_def]
      have hEmp : {val : ℝ | ∃ dM dP,
          FrontierSlackFeasible table1X table1Y table1PQ table1PQ
            (![0, 9 / 8] + eps.1) (![1, 0] + eps.2) dM dP ∧
          val = gMinus (![0, 9 / 8] + eps.1) dM * hPlus (![1, 0] + eps.2) dP} = ∅ := by
        ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨dM, dP, ⟨hdM, hdP, hFront⟩, _⟩
        exact hNotT (pps_mono hFront.1 (fun i ↦ by simp only [Pi.sub_apply]; linarith [hdM i])
          (fun r ↦ by simp only [Pi.add_apply]; linarith [hdP r]))
      rw [hEmp, Real.sSup_empty]
    exact ⟨eps, hepsMem, hepsDist, hNotT, hFS0, hFB0⟩
  refine ⟨5, 2, 2, 2, 2, inferInstance, inferInstance, inferInstance,
    table1X, table1Y, table1PQ, table1PQ, ![0, 9 / 8], ![1, 0], hXPos,
    table1PQ_satisfiesVcon, table1PQ_satisfiesVconNonempty, table1PQ_satisfiesUcon,
    hDom, hFS1, hFB1, fun d hd ↦ ?_, ?_, ?_⟩
  · obtain ⟨eps, hepsMem, hepsDist, hNotT, _⟩ := hPertBad d hd
    exact ⟨eps, hepsMem, hepsDist, hNotT⟩
  · intro hTend
    rw [Metric.tendsto_nhdsWithin_nhds] at hTend
    obtain ⟨d, hd, hBound⟩ := hTend (1 / 2) (by norm_num)
    obtain ⟨eps, hepsMem, hepsDist, _, hFS0, _⟩ := hPertBad d hd
    have hLt := hBound hepsMem hepsDist
    rw [hFS1, hFS0, Real.dist_eq] at hLt
    norm_num at hLt
  · intro hTend
    rw [Metric.tendsto_nhdsWithin_nhds] at hTend
    obtain ⟨d, hd, hBound⟩ := hTend (1 / 2) (by norm_num)
    obtain ⟨eps, hepsMem, hepsDist, _, _, hFB0⟩ := hPertBad d hd
    have hLt := hBound hepsMem hepsDist
    rw [hFB1, hFB0, Real.dist_eq] at hLt
    norm_num at hLt

end Theorem11AndDisproof

end Papers.arxiv_2404_14820
