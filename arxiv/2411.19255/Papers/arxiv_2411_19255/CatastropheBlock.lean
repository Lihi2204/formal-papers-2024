module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.Auxiliary
public import Papers.arxiv_2411_19255.RateAndLDP

/-!
# Section 3 Shared Catastrophe-Block and Poisson-Tail Estimates

This module formalizes the shared Section 3 probability estimates and Poisson tail lemmas of
Logachov, Logachova, and Yambartsev (`arXiv:2411.19255`, `cimart.tex:378-563, 662-680`), used
across the proofs of Theorems 2.4, 2.5, and 2.6.

## Main definitions and results

- `histMap`, `exists_measurable_comp_histMap_eq_ν₂`, `exists_measurable_comp_histMap_eq_preState`,
  `exists_measurable_comp_histMap_eq_postState`, `exists_measurable_comp_histMap_eq_ζ_preState`,
  `measurableSet_comap_histMap_of_exists`: history-measurability lemmas via rational right-limits
  for use with `UniformCatastropheModel.indepFun_ζ_history`.
- `sum_zeta_Ioc_lt_of_exists_le_and_forall_gt`: deterministic catastrophe-sum bound on an interval
  where `ξ` drops to at most `m` on `[s₀, s₁]` and stays strictly above `m` on `[s₁, s₂]`
  (`cimart.tex:423-426`).
- `prob_catastrophe_block_le`: recursive probability bound on a catastrophe block with at least `N`
  catastrophes, total disaster size at most `S`, and trajectory strictly above `m`
  (`cimart.tex:441-558`).
- `prob_stay_above_block_le`: combined block probability bound `P_{1r}` (`cimart.tex:378-437,
  554-563`).
- `liminf_xi_tail_ge_variational`: shared variational logarithmic lower bound for right tails of
  `ξ_T(1)` (`cimart.tex:662-680`).
- `limsup_poisson_upper_and_lower_tail_le`: shared logarithmic upper bound for the joint event of
  an upper tail of `ν₁` and a lower tail of `ν₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Section 1: History-Measurability via Rational Right-Limits -/

/-- The history map `((ν₁, ν₂), (τ, ζ_0, ..., ζ_k))` appearing in
`UniformCatastropheModel.indepFun_ζ_history` (`cimart.tex:493-507`). -/
def histMap [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (k : ℕ) (ω : Ω) :
    (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) :=
  ((fun t : ℝ ↦ (M.ν₁ t ω, M.ν₂ t ω)),
   (fun j : ℕ ↦ M.τ j ω, fun (j : Fin (k + 1)) (m' : ℕ) ↦ M.ζ j.1 m' ω))

/-- Definitional equality for `histMap`. -/
theorem histMap_def [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (k : ℕ) (ω : Ω) :
    histMap M k ω =
      ((fun t : ℝ ↦ (M.ν₁ t ω, M.ν₂ t ω)),
       (fun j : ℕ ↦ M.τ j ω, fun (j : Fin (k + 1)) (m' : ℕ) ↦ M.ζ j.1 m' ω)) := by
  rfl

/-- Rational right-limit evaluation of the first coordinate of `g : ℝ → ℕ × ℕ` at `t : ℝ`. -/
private def rightLimFst (g : ℝ → ℕ × ℕ) (t : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ q : ℚ, t < (q : ℝ) ∧ (g (q : ℝ)).1 ≤ n}

private theorem le_rightLimFst_iff (g : ℝ → ℕ × ℕ) (t : ℝ) (n : ℕ) :
    n ≤ rightLimFst g t ↔ ∀ q : ℚ, t < (q : ℝ) → n ≤ (g (q : ℝ)).1 := by
  classical
  let S : Set ℕ := {m : ℕ | ∃ q : ℚ, t < (q : ℝ) ∧ (g (q : ℝ)).1 ≤ m}
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_gt t
    exact ⟨(g (q : ℝ)).1, q, hq, le_rfl⟩
  change n ≤ sInf S ↔ _
  constructor
  · intro h q hq
    exact h.trans (Nat.sInf_le ⟨q, hq, le_rfl⟩)
  · intro h
    obtain ⟨q, hq, hle⟩ := Nat.sInf_mem hne
    exact (h q hq).trans hle

private theorem rightLimFst_eq_ν₁ [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (t : ℝ) (ω : Ω) :
    rightLimFst (fun s : ℝ ↦ (M.ν₁ s ω, M.ν₂ s ω)) t = M.ν₁ t ω := by
  refine le_antisymm ?_ ?_
  · exact (M.le_ν₁_iff_forall_rat_gt ω t _).mpr
      ((le_rightLimFst_iff (fun s ↦ (M.ν₁ s ω, M.ν₂ s ω)) t _).mp le_rfl)
  · exact (le_rightLimFst_iff (fun s ↦ (M.ν₁ s ω, M.ν₂ s ω)) t _).mpr
      ((M.le_ν₁_iff_forall_rat_gt ω t _).mp le_rfl)

private theorem measurable_rightLimFst {α : Type*} [MeasurableSpace α]
    {G : α → ℝ → ℕ × ℕ} (hG : Measurable G) {X : α → ℝ} (hX : Measurable X) :
    Measurable (fun a ↦ rightLimFst (G a) (X a)) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hge : ∀ m : ℕ, MeasurableSet {a | m ≤ rightLimFst (G a) (X a)} := by
    intro m
    have heq : {a | m ≤ rightLimFst (G a) (X a)} =
        ⋂ q : ℚ, ({a | (q : ℝ) ≤ X a} ∪ {a | m ≤ (G a (q : ℝ)).1}) := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_union, le_rightLimFst_iff]
      constructor
      · intro h q
        rcases le_or_gt (q : ℝ) (X a) with hle | hlt
        · exact Or.inl hle
        · exact Or.inr (h q hlt)
      · intro h q hq
        rcases h q with hle | hm
        · exact absurd hq (not_lt.mpr hle)
        · exact hm
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ (hX measurableSet_Ici).union ?_
    have hcoord : Measurable (fun a ↦ (G a (q : ℝ)).1) :=
      measurable_fst.comp ((measurable_pi_apply (q : ℝ)).comp hG)
    exact hcoord (MeasurableSet.of_discrete (s := Ici m))
  have hsing : (fun a ↦ rightLimFst (G a) (X a)) ⁻¹' {n} =
      {a | n ≤ rightLimFst (G a) (X a)} \ {a | n + 1 ≤ rightLimFst (G a) (X a)} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
    omega
  rw [hsing]
  exact (hge n).diff (hge (n + 1))

/-- Measurable recursive reconstruction of `(preState x j, postState x j)` on the history space up
to catastrophe index `k`. -/
private def histStates (k x : ℕ) :
    ℕ → ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → ℕ × ℕ
  | 0, _ => (x, x)
  | j + 1, h =>
      let prevPost := (histStates k x j h).2
      let pre := prevPost + (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j))
      let z : ℤ := if hj : j + 1 < k + 1 then h.2.2 ⟨j + 1, hj⟩ pre else 0
      let post := Int.toNat ((pre : ℤ) - z)
      (pre, post)

private theorem measurable_histStates (k x : ℕ) : ∀ j : ℕ, Measurable (histStates k x j)
  | 0 => measurable_const
  | j + 1 => by
    have ih := measurable_histStates k x j
    have hτ : ∀ i : ℕ,
        Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦ h.2.1 i) :=
      fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    have hpre :
        Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
          (histStates k x j h).2 +
            (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j))) :=
      (measurable_snd.comp ih).add
        ((measurable_rightLimFst measurable_fst (hτ (j + 1))).sub
          (measurable_rightLimFst measurable_fst (hτ j)))
    have hz :
        Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
          if hj : j + 1 < k + 1 then
            h.2.2 ⟨j + 1, hj⟩ ((histStates k x j h).2 +
              (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j)))
          else 0) := by
      by_cases hj : j + 1 < k + 1
      · simp only [hj, ↓reduceDIte]
        refine measurable_to_countable' fun z ↦ ?_
        have heq :
            (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
              h.2.2 ⟨j + 1, hj⟩ ((histStates k x j h).2 +
                (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j)))) ⁻¹' {z} =
              ⋃ m : ℕ,
                ({h | (histStates k x j h).2 +
                    (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j)) = m} ∩
                 {h | h.2.2 ⟨j + 1, hj⟩ m = z}) := by
          ext h
          simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun hEq ↦ ⟨_, rfl, hEq⟩, fun ⟨m, hm, hEq⟩ ↦ hm ▸ hEq⟩
        rw [heq]
        refine MeasurableSet.iUnion fun m ↦ (hpre (measurableSet_singleton m)).inter ?_
        have hζm :
            Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
              h.2.2 ⟨j + 1, hj⟩ m) :=
          (measurable_pi_apply m).comp
            ((measurable_pi_apply (⟨j + 1, hj⟩ : Fin (k + 1))).comp
              (measurable_snd.comp measurable_snd))
        exact hζm (measurableSet_singleton z)
      · simp only [hj, ↓reduceDIte]
        exact measurable_const
    have hpost :
        Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
          Int.toNat ((((histStates k x j h).2 +
            (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j)) : ℕ) : ℤ) -
            if hj : j + 1 < k + 1 then
              h.2.2 ⟨j + 1, hj⟩ ((histStates k x j h).2 +
                (rightLimFst h.1 (h.2.1 (j + 1)) - rightLimFst h.1 (h.2.1 j)))
            else 0)) :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp hpre).sub hz)
    exact hpre.prodMk hpost

private theorem histStates_comp_histMap_eq [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (k x : ℕ) :
    ∀ {j : ℕ}, j ≤ k → ∀ ω : Ω,
      histStates k x j (histMap M k ω) = (M.preState x j ω, M.postState x j ω)
  | 0, _, _ => by simp [histStates]
  | j + 1, hj, ω => by
    have ih := histStates_comp_histMap_eq M k x (Nat.le_of_succ_le hj) ω
    have hlt : j + 1 < k + 1 := Nat.lt_succ_of_le hj
    have hpost_prev : (histStates k x j (histMap M k ω)).2 = M.postState x j ω :=
      congrArg Prod.snd ih
    have hpre :
        (histStates k x (j + 1) (histMap M k ω)).1 = M.preState x (j + 1) ω := by
      dsimp only [histStates]
      rw [hpost_prev]
      simp only [histMap_def, rightLimFst_eq_ν₁, M.preState_succ]
    have hpost :
        (histStates k x (j + 1) (histMap M k ω)).2 = M.postState x (j + 1) ω := by
      have hpre' :
          (histStates k x j (histMap M k ω)).2 +
            (rightLimFst (histMap M k ω).1 ((histMap M k ω).2.1 (j + 1)) -
              rightLimFst (histMap M k ω).1 ((histMap M k ω).2.1 j)) =
            M.preState x (j + 1) ω := hpre
      dsimp only [histStates]
      simp only [hlt, ↓reduceDIte]
      rw [hpre', histMap_def, M.postState_succ]
    exact Prod.ext hpre hpost

/-- The catastrophe count `M.ν₂ s` factors through a measurable map of `histMap M k`. -/
theorem exists_measurable_comp_histMap_eq_ν₂ [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (k : ℕ) (s : ℝ) :
    ∃ f : ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → ℕ,
      Measurable f ∧ ∀ ω : Ω, f (histMap M k ω) = M.ν₂ s ω :=
  ⟨fun h ↦ (h.1 s).2, measurable_snd.comp ((measurable_pi_apply s).comp measurable_fst),
    fun _ ↦ rfl⟩

/-- For every `j ≤ k + 1`, the pre-catastrophe state `M.preState x j` factors through a measurable
map of `histMap M k` (`cimart.tex:493-507`). -/
theorem exists_measurable_comp_histMap_eq_preState [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (k x : ℕ)
    {j : ℕ} (hj : j ≤ k + 1) :
    ∃ f : ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → ℕ,
      Measurable f ∧ ∀ ω : Ω, f (histMap M k ω) = M.preState x j ω := by
  refine ⟨fun h ↦ (histStates k x j h).1, measurable_fst.comp (measurable_histStates k x j), ?_⟩
  intro ω
  cases j with
  | zero => simp [histStates]
  | succ j =>
    have ih := histStates_comp_histMap_eq M k x (Nat.le_of_succ_le_succ hj) ω
    have hpost_prev : (histStates k x j (histMap M k ω)).2 = M.postState x j ω :=
      congrArg Prod.snd ih
    dsimp only [histStates]
    rw [hpost_prev]
    simp only [histMap_def, rightLimFst_eq_ν₁, M.preState_succ]

/-- For every `j ≤ k`, the post-catastrophe state `M.postState x j` factors through a measurable
map of `histMap M k`. -/
theorem exists_measurable_comp_histMap_eq_postState [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (k x : ℕ)
    {j : ℕ} (hj : j ≤ k) :
    ∃ f : ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → ℕ,
      Measurable f ∧ ∀ ω : Ω, f (histMap M k ω) = M.postState x j ω :=
  ⟨fun h ↦ (histStates k x j h).2, measurable_snd.comp (measurable_histStates k x j),
    fun ω ↦ congrArg Prod.snd (histStates_comp_histMap_eq M k x hj ω)⟩

/-- For every `j ≤ k`, the realized catastrophe size `M.ζ j (M.preState x j ω) ω` factors through
a measurable map of `histMap M k` (`cimart.tex:493-507`). -/
theorem exists_measurable_comp_histMap_eq_ζ_preState [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (k x : ℕ)
    {j : ℕ} (hj : j ≤ k) :
    ∃ f : ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → ℤ,
      Measurable f ∧ ∀ ω : Ω, f (histMap M k ω) = M.ζ j (M.preState x j ω) ω := by
  have hlt : j < k + 1 := Nat.lt_succ_of_le hj
  refine ⟨fun h ↦ h.2.2 ⟨j, hlt⟩ (histStates k x j h).1, ?_, ?_⟩
  · refine measurable_to_countable' fun z ↦ ?_
    have heq :
        (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
          h.2.2 ⟨j, hlt⟩ (histStates k x j h).1) ⁻¹' {z} =
          ⋃ m : ℕ, ({h | (histStates k x j h).1 = m} ∩ {h | h.2.2 ⟨j, hlt⟩ m = z}) := by
      ext h
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hEq ↦ ⟨_, rfl, hEq⟩, fun ⟨m, hm, hEq⟩ ↦ hm ▸ hEq⟩
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦
      ((measurable_fst.comp (measurable_histStates k x j)) (measurableSet_singleton m)).inter ?_
    have hζm :
        Measurable (fun h : (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ)) ↦
          h.2.2 ⟨j, hlt⟩ m) :=
      (measurable_pi_apply m).comp
        ((measurable_pi_apply (⟨j, hlt⟩ : Fin (k + 1))).comp
          (measurable_snd.comp measurable_snd))
    exact hζm (measurableSet_singleton z)
  · intro ω
    have hpre : (histStates k x j (histMap M k ω)).1 = M.preState x j ω :=
      congrArg Prod.fst (histStates_comp_histMap_eq M k x hj ω)
    dsimp only
    rw [hpre]
    rfl

/-- Any preimage of a measurable set under a variable factoring measurably through `histMap M k`
is measurable with respect to `MeasurableSpace.comap (histMap M k) inferInstance`. -/
theorem measurableSet_comap_histMap_of_exists [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (k : ℕ)
    {β : Type*} [MeasurableSpace β] {X : Ω → β} {B : Set β} (hB : MeasurableSet B)
    (hX : ∃ f : ((ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))) → β,
      Measurable f ∧ ∀ ω : Ω, f (histMap M k ω) = X ω) :
    MeasurableSet[MeasurableSpace.comap (histMap M k) inferInstance] {ω | X ω ∈ B} := by
  obtain ⟨f, hf, hEq⟩ := hX
  refine ⟨f ⁻¹' B, hf hB, ?_⟩
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, hEq ω]

/-! ### Section 2: Deterministic Catastrophe-Sum Bound (`cimart.tex:423-426`) -/

/-- **Deterministic catastrophe-sum bound (`cimart.tex:423-426`)**: If `ξ` drops to at most `m ≥ 1`
somewhere in `[s₀, s₁]` and stays strictly above `m` throughout `[s₁, s₂]`, then the total
catastrophe size on `(s₁, s₂]` is strictly less than the number of upward jumps `ν₁(s₂) - ν₁(s₀)`
on `(s₀, s₂]`. -/
theorem sum_zeta_Ioc_lt_of_exists_le_and_forall_gt [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    {m : ℕ} (hm : 1 ≤ m) {ω : Ω}
    (hlo : ∃ u ∈ Icc s₀ s₁, M.xi u ω ≤ m) (hhi : ∀ u ∈ Icc s₁ s₂, m < M.xi u ω) :
    (∑ k ∈ Finset.Ioc (M.ν₂ s₁ ω) (M.ν₂ s₂ ω), M.ζ k (M.preState 0 k ω) ω : ℤ) <
      ((M.ν₁ s₂ ω - M.ν₁ s₀ ω : ℕ) : ℤ) := by
  obtain ⟨u, ⟨hu₀, hu₁⟩, hxi_u⟩ := hlo
  have hxi_s₁ := M.xiFrom_le_max_add_nu1_sub 0 (hs₀.trans hu₀) hu₁ ω
  have hxi_s₂ : m < M.xi s₂ ω := hhi s₂ ⟨hs₁₂, le_rfl⟩
  have hsub := M.xiFrom_intCast_sub_eq 0 (hs₀.trans hs₀₁) hs₁₂ ω
  have hν₀u : M.ν₁ s₀ ω ≤ M.ν₁ u ω := M.ν₁_mono ω hu₀
  have hνu₁ : M.ν₁ u ω ≤ M.ν₁ s₁ ω := M.ν₁_mono ω hu₁
  have hν₁₂ : M.ν₁ s₁ ω ≤ M.ν₁ s₂ ω := M.ν₁_mono ω hs₁₂
  have hcast : ((M.ν₁ s₂ ω - M.ν₁ s₀ ω : ℕ) : ℤ) = (M.ν₁ s₂ ω : ℤ) - (M.ν₁ s₀ ω : ℤ) :=
    Nat.cast_sub (hν₀u.trans (hνu₁.trans hν₁₂))
  rw [hcast]
  simp only [M.xi_eq_xiFrom_zero] at hxi_u hxi_s₂
  omega

/-! ### Section 3: Truncated Catastrophe Block Bound (`cimart.tex:441-558`) -/

/-- The `n`-step event for a fixed initial catastrophe count `k₀` and jump tuple `h : Fin N → ℕ`
in the recursive bound (\ref{02.03.1})–(\ref{02.03.5}) (`cimart.tex:468-543`). -/
private def blockStepEvent [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (s : ℝ) (m N k₀ : ℕ)
    (h : Fin N → ℕ) (n : ℕ) : Set Ω :=
  {ω | M.ν₂ s ω = k₀ ∧
    ∀ j : Fin N, j.1 < n →
      m < M.preState 0 (k₀ + j.1 + 1) ω ∧
        M.ζ (k₀ + j.1 + 1) (M.preState 0 (k₀ + j.1 + 1) ω) ω = (h j : ℤ)}

private theorem measurableSet_blockStepEvent [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (s : ℝ)
    (m N k₀ : ℕ) (h : Fin N → ℕ) (n : ℕ) :
    MeasurableSet (blockStepEvent M s m N k₀ h n) := by
  have heq : blockStepEvent M s m N k₀ h n =
      {ω | M.ν₂ s ω = k₀} ∩
        ⋂ (j : Fin N), ⋂ (_ : j.1 < n),
          ({ω | m < M.preState 0 (k₀ + j.1 + 1) ω} ∩
           {ω | M.ζ (k₀ + j.1 + 1) (M.preState 0 (k₀ + j.1 + 1) ω) ω = (h j : ℤ)}) := by
    ext ω
    simp [blockStepEvent]
  rw [heq]
  refine (M.measurable_ν₂ s (measurableSet_singleton k₀)).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine (M.measurable_preState 0 (k₀ + j.1 + 1) (MeasurableSet.of_discrete (s := Ioi m))).inter ?_
  have hζ_pre :
      {ω | M.ζ (k₀ + j.1 + 1) (M.preState 0 (k₀ + j.1 + 1) ω) ω = (h j : ℤ)} =
        ⋃ M' : ℕ, ({ω | M.preState 0 (k₀ + j.1 + 1) ω = M'} ∩
          {ω | M.ζ (k₀ + j.1 + 1) M' ω = (h j : ℤ)}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hEq ↦ ⟨_, rfl, hEq⟩, fun ⟨M', hM', hEq⟩ ↦ hM' ▸ hEq⟩
  rw [hζ_pre]
  exact MeasurableSet.iUnion fun M' ↦
    (M.measurable_preState 0 (k₀ + j.1 + 1) (measurableSet_singleton M')).inter
      (M.measurable_ζ (k₀ + j.1 + 1) M' (measurableSet_singleton (h j : ℤ)))

private theorem measurableSet_comap_blockStepEvent [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (s : ℝ)
    (m N k₀ : ℕ) (h : Fin N → ℕ) (n : ℕ) :
    MeasurableSet[MeasurableSpace.comap (histMap M (k₀ + n)) inferInstance]
      (blockStepEvent M s m N k₀ h n) := by
  have heq : blockStepEvent M s m N k₀ h n =
      {ω | M.ν₂ s ω ∈ ({k₀} : Set ℕ)} ∩
        ⋂ (j : Fin N), ⋂ (_ : j.1 < n),
          ({ω | M.preState 0 (k₀ + j.1 + 1) ω ∈ Ioi m} ∩
           {ω | M.ζ (k₀ + j.1 + 1) (M.preState 0 (k₀ + j.1 + 1) ω) ω ∈ ({(h j : ℤ)} : Set ℤ)}) := by
    ext ω
    simp [blockStepEvent]
  rw [heq]
  refine (measurableSet_comap_histMap_of_exists M (k₀ + n) (measurableSet_singleton k₀)
    (exists_measurable_comp_histMap_eq_ν₂ M (k₀ + n) s)).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
  have hle : k₀ + j.1 + 1 ≤ k₀ + n := by omega
  refine (measurableSet_comap_histMap_of_exists M (k₀ + n)
    (MeasurableSet.of_discrete (s := Ioi m))
    (exists_measurable_comp_histMap_eq_preState M (k₀ + n) 0 (hle.trans (Nat.le_succ _)))).inter ?_
  exact measurableSet_comap_histMap_of_exists M (k₀ + n) (measurableSet_singleton (h j : ℤ))
    (exists_measurable_comp_histMap_eq_ζ_preState M (k₀ + n) 0 hle)

/-- Single-step uniform upper bound `P(ζ_k(M') = r) ≤ 1 / m` whenever `0 < k`, `1 ≤ m < M'`, and
`1 ≤ r`. -/
private theorem prob_zeta_eq_le_of_lt [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {k m M' r : ℕ}
    (hk : 0 < k) (hm : 1 ≤ m) (hM' : m < M') (hr : 1 ≤ r) :
    P {ω | M.ζ k M' ω = (r : ℤ)} ≤ ENNReal.ofReal (1 / (m : ℝ)) := by
  by_cases hrM' : r ≤ M'
  · rw [M.ζ_uniform hk hr hrM']
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hle : (m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'.le
    exact one_div_le_one_div_of_le hm_pos hle
  · have hemp : {ω | M.ζ k M' ω = (r : ℤ)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hM'_pos : 0 < M' := by omega
      have hle := (M.ζ_mem_Icc hk hM'_pos ω).2
      omega
    rw [hemp, measure_empty]
    exact zero_le

/-- Recursive probability bound (\ref{02.03.5}) (`cimart.tex:492-543`): for every `n ≤ N`,
`P (blockStepEvent M s m N k₀ h n) ≤ (1 / m) ^ n * P {ω | M.ν₂ s ω = k₀}`. -/
private theorem measure_blockStepEvent_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (s : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (N k₀ : ℕ) {h : Fin N → ℕ} (hh : ∀ l : Fin N, 1 ≤ h l) :
    ∀ {n : ℕ}, n ≤ N →
      P (blockStepEvent M s m N k₀ h n) ≤
        (ENNReal.ofReal (1 / (m : ℝ))) ^ n * P {ω | M.ν₂ s ω = k₀}
  | 0, _ => by
    have h0 : blockStepEvent M s m N k₀ h 0 = {ω | M.ν₂ s ω = k₀} := by
      ext ω
      simp [blockStepEvent]
    rw [h0, pow_zero, one_mul]
  | n + 1, hn => by
    have ih := measure_blockStepEvent_le M s hm N k₀ hh (Nat.le_of_succ_le hn)
    let jn : Fin N := ⟨n, hn⟩
    let A : ℕ → Set Ω := fun d ↦
      blockStepEvent M s m N k₀ h n ∩ {ω | M.preState 0 (k₀ + n + 1) ω = m + 1 + d}
    let B : ℕ → Set Ω := fun d ↦
      {ω | M.ζ (k₀ + n + 1) (m + 1 + d) ω = (h jn : ℤ)}
    have hsub : blockStepEvent M s m N k₀ h (n + 1) ⊆ ⋃ d : ℕ, (B d ∩ A d) := by
      intro ω hω
      have hprev : ω ∈ blockStepEvent M s m N k₀ h n :=
        ⟨hω.1, fun j hj ↦ hω.2 j (Nat.lt_succ_of_lt hj)⟩
      have hcur :
          m < M.preState 0 (k₀ + n + 1) ω ∧
            M.ζ (k₀ + n + 1) (M.preState 0 (k₀ + n + 1) ω) ω = (h jn : ℤ) :=
        hω.2 jn (Nat.lt_succ_self n)
      refine mem_iUnion.mpr ⟨M.preState 0 (k₀ + n + 1) ω - (m + 1), ?_, hprev, ?_⟩
      · have hEq : m + 1 + (M.preState 0 (k₀ + n + 1) ω - (m + 1)) =
            M.preState 0 (k₀ + n + 1) ω := by omega
        change M.ζ (k₀ + n + 1) (m + 1 + (M.preState 0 (k₀ + n + 1) ω - (m + 1))) ω = (h jn : ℤ)
        rw [hEq]
        exact hcur.2
      · change M.preState 0 (k₀ + n + 1) ω = m + 1 + (M.preState 0 (k₀ + n + 1) ω - (m + 1))
        omega
    have hstep_d : ∀ d : ℕ, P (B d ∩ A d) ≤ ENNReal.ofReal (1 / (m : ℝ)) * P (A d) := by
      intro d
      have hind := M.indepFun_ζ_history (k₀ + n) (m + 1 + d)
      have hB_meas :
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ζ (k₀ + n + 1) (m + 1 + d) ω)
            inferInstance] (B d) :=
        ⟨{(h jn : ℤ)}, measurableSet_singleton _, rfl⟩
      have hA_meas :
          MeasurableSet[MeasurableSpace.comap (histMap M (k₀ + n)) inferInstance] (A d) :=
        (measurableSet_comap_blockStepEvent M s m N k₀ h n).inter
          (measurableSet_comap_histMap_of_exists M (k₀ + n)
            (measurableSet_singleton (m + 1 + d))
            (exists_measurable_comp_histMap_eq_preState M (k₀ + n) 0 le_rfl))
      have hfac : P (B d ∩ A d) = P (B d) * P (A d) := hind.meas_inter hB_meas hA_meas
      rw [hfac]
      exact mul_le_mul_of_nonneg_right
        (prob_zeta_eq_le_of_lt M (Nat.add_pos_right _ zero_lt_one) hm (by omega) (hh jn))
        zero_le
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro d₁ d₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      have h1 : M.preState 0 (k₀ + n + 1) ω = m + 1 + d₁ := h₁.2
      have h2 : M.preState 0 (k₀ + n + 1) ω = m + 1 + d₂ := h₂.2
      exact hne (by omega)
    have hA_meas_amb : ∀ d : ℕ, MeasurableSet (A d) := fun d ↦
      (measurableSet_blockStepEvent M s m N k₀ h n).inter
        (M.measurable_preState 0 (k₀ + n + 1) (measurableSet_singleton (m + 1 + d)))
    have htsum_A : ∑' d : ℕ, P (A d) ≤ P (blockStepEvent M s m N k₀ h n) := by
      rw [← measure_iUnion hdisj hA_meas_amb]
      exact measure_mono (iUnion_subset fun d ↦ inter_subset_left)
    calc
      P (blockStepEvent M s m N k₀ h (n + 1))
          ≤ P (⋃ d : ℕ, (B d ∩ A d)) := measure_mono hsub
      _ ≤ ∑' d : ℕ, P (B d ∩ A d) := measure_iUnion_le _
      _ ≤ ∑' d : ℕ, ENNReal.ofReal (1 / (m : ℝ)) * P (A d) := tsum_le_tsum hstep_d
      _ = ENNReal.ofReal (1 / (m : ℝ)) * ∑' d : ℕ, P (A d) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1 / (m : ℝ)) * P (blockStepEvent M s m N k₀ h n) :=
          mul_le_mul_of_nonneg_left htsum_A zero_le
      _ ≤ ENNReal.ofReal (1 / (m : ℝ)) *
            ((ENNReal.ofReal (1 / (m : ℝ))) ^ n * P {ω | M.ν₂ s ω = k₀}) :=
          mul_le_mul_of_nonneg_left ih zero_le
      _ = (ENNReal.ofReal (1 / (m : ℝ))) ^ (n + 1) * P {ω | M.ν₂ s ω = k₀} := by
          rw [pow_succ', mul_assoc]

/-- Reindexing a sum over `Finset.Ioc k₀ (k₀ + N)` as a sum over `Fin N`. -/
private theorem sum_Ioc_add_eq_sum_fin {α : Type*} [AddCommMonoid α]
    (k₀ N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Ioc k₀ (k₀ + N), f k = ∑ l : Fin N, f (k₀ + l.1 + 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right k₀ N),
      Fin.sum_univ_castSucc, ih]
    rfl

/-- **Truncated catastrophe block bound (`cimart.tex:441-558`)**: On `[s, t]`, the event that `ξ`
stays strictly above `m ≥ 1`, at least `N` catastrophes occur, and the total disaster size on
`(s, t]` is at most `S` has probability at most `(1 / m) ^ N * Real.exp S`. -/
theorem prob_catastrophe_block_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu)
    {s t : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (S : ℝ) :
    P.real {ω | (∀ u ∈ Icc s t, m < M.xi u ω) ∧ N ≤ M.ν₂ t ω - M.ν₂ s ω ∧
        (∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω), M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ S} ≤
      (1 / (m : ℝ)) ^ N * Real.exp S := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  let E : Set Ω := {ω | (∀ u ∈ Icc s t, m < M.xi u ω) ∧ N ≤ M.ν₂ t ω - M.ν₂ s ω ∧
    (∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω), M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ S}
  have hpre_gt : ∀ ω ∈ E, ∀ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω),
      m < M.preState 0 k ω ∧ 1 ≤ M.ζ k (M.preState 0 k ω) ω := by
    intro ω hω k hk
    obtain ⟨u, hu, hle⟩ := M.exists_mem_Icc_xiFrom_le_preState 0 hs ω hk
    have hxi_u : m < M.xiFrom 0 u ω := by simpa only [M.xi_eq_xiFrom_zero] using hω.1 u hu
    have hgt : m < M.preState 0 k ω := lt_of_lt_of_le hxi_u hle
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
    have hpre_pos : 0 < M.preState 0 k ω := by omega
    have hζ1 : 1 ≤ M.ζ k (M.preState 0 k ω) ω :=
      (M.ζ_mem_Icc hk_pos hpre_pos ω).1
    exact ⟨hgt, hζ1⟩
  rcases lt_or_ge S 0 with hS_neg | hS_nonneg
  · have hemp : E = ∅ := by
      ext ω
      simp only [mem_empty_iff_false, iff_false]
      intro hω
      have hsum_nonneg :
          (0 : ℝ) ≤ ∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω),
            (M.ζ k (M.preState 0 k ω) ω : ℝ) := by
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have h1 := (hpre_gt ω hω k hk).2
        exact_mod_cast (show (0 : ℤ) ≤ M.ζ k (M.preState 0 k ω) ω by omega)
      have hsum_le :
          ∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω), (M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ S := by
        simpa [Int.cast_sum] using hω.2.2
      linarith
    change P.real E ≤ _
    rw [hemp, measureReal_empty]
    positivity
  · let M_max : ℕ := ⌊S⌋₊
    have hsub : E ⊆ ⋃ h ∈ catastropheTupleSet N M_max S,
        ⋃ k₀ : ℕ, blockStepEvent M s m N k₀ h N := by
      intro ω hω
      let k₀ : ℕ := M.ν₂ s ω
      let h : Fin N → ℕ := fun l ↦
        Int.toNat (M.ζ (k₀ + l.1 + 1) (M.preState 0 (k₀ + l.1 + 1) ω) ω)
      have hk_mem : ∀ l : Fin N, k₀ + l.1 + 1 ∈ Finset.Ioc k₀ (M.ν₂ t ω) := by
        intro l
        rw [Finset.mem_Ioc]
        have hN := hω.2.1
        have hl := l.2
        omega
      have h_eq : ∀ l : Fin N,
          (h l : ℤ) = M.ζ (k₀ + l.1 + 1) (M.preState 0 (k₀ + l.1 + 1) ω) ω := by
        intro l
        have h1 := (hpre_gt ω hω _ (hk_mem l)).2
        exact Int.toNat_of_nonneg (by omega)
      have hsum_le_S : ∑ l : Fin N, (h l : ℝ) ≤ S := by
        have hsub_fin : Finset.Ioc k₀ (k₀ + N) ⊆ Finset.Ioc k₀ (M.ν₂ t ω) := by
          intro k hk
          rw [Finset.mem_Ioc] at hk ⊢
          have hN := hω.2.1
          omega
        have h1 : ∑ l : Fin N, (h l : ℝ) =
            ∑ k ∈ Finset.Ioc k₀ (k₀ + N), (M.ζ k (M.preState 0 k ω) ω : ℝ) := by
          rw [sum_Ioc_add_eq_sum_fin]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact_mod_cast h_eq l
        rw [h1]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun k hk _ ↦ ?_).trans ?_
        · have hz1 := (hpre_gt ω hω k hk).2
          exact_mod_cast (show (0 : ℤ) ≤ M.ζ k (M.preState 0 k ω) ω by omega)
        · simpa [Int.cast_sum] using hω.2.2
      have hh_mem : h ∈ catastropheTupleSet N M_max S := by
        rw [mem_catastropheTupleSet]
        refine ⟨fun l ↦ ⟨?_, ?_⟩, hsum_le_S⟩
        · have h1 := (hpre_gt ω hω _ (hk_mem l)).2
          have hcast := h_eq l
          omega
        · refine Nat.le_floor ?_
          have hle_sum : (h l : ℝ) ≤ ∑ l' : Fin N, (h l' : ℝ) :=
            Finset.single_le_sum (fun l' _ ↦ Nat.cast_nonneg (h l')) (Finset.mem_univ l)
          exact hle_sum.trans hsum_le_S
      refine mem_iUnion₂.mpr ⟨h, hh_mem, mem_iUnion.mpr ⟨k₀, rfl, fun j _ ↦ ?_⟩⟩
      exact ⟨(hpre_gt ω hω _ (hk_mem j)).1, (h_eq j).symm⟩
    have hsum_ν₂ : ∑' k₀ : ℕ, P {ω | M.ν₂ s ω = k₀} = 1 := by
      have hdisj : Pairwise (Function.onFun Disjoint fun k₀ : ℕ ↦ {ω | M.ν₂ s ω = k₀}) := by
        intro a b hab
        rw [Function.onFun, Set.disjoint_left]
        intro ω ha hb
        exact hab (ha.symm.trans hb)
      have hmeas : ∀ k₀ : ℕ, MeasurableSet {ω | M.ν₂ s ω = k₀} :=
        fun k₀ ↦ M.measurable_ν₂ s (measurableSet_singleton k₀)
      rw [← measure_iUnion hdisj hmeas]
      have huniv : (⋃ k₀ : ℕ, {ω | M.ν₂ s ω = k₀}) = univ := by
        ext ω
        simp
      rw [huniv, measure_univ]
    have hle_ennreal :
        P E ≤ ENNReal.ofReal (((catastropheTupleSet N M_max S).card : ℝ) * (1 / (m : ℝ)) ^ N) := by
      calc
        P E ≤ P (⋃ h ∈ catastropheTupleSet N M_max S,
                ⋃ k₀ : ℕ, blockStepEvent M s m N k₀ h N) := measure_mono hsub
        _ ≤ ∑ h ∈ catastropheTupleSet N M_max S,
              P (⋃ k₀ : ℕ, blockStepEvent M s m N k₀ h N) := measure_biUnion_finset_le _ _
        _ ≤ ∑ h ∈ catastropheTupleSet N M_max S,
              ∑' k₀ : ℕ, P (blockStepEvent M s m N k₀ h N) :=
            Finset.sum_le_sum fun _ _ ↦ measure_iUnion_le _
        _ ≤ ∑ _h ∈ catastropheTupleSet N M_max S,
              ∑' k₀ : ℕ, (ENNReal.ofReal (1 / (m : ℝ))) ^ N * P {ω | M.ν₂ s ω = k₀} := by
            refine Finset.sum_le_sum fun h hh ↦ tsum_le_tsum fun k₀ ↦ ?_
            exact measure_blockStepEvent_le M s hm N k₀
              (fun l ↦ ((mem_catastropheTupleSet.mp hh).1 l).1) le_rfl
        _ = ∑ _h ∈ catastropheTupleSet N M_max S, (ENNReal.ofReal (1 / (m : ℝ))) ^ N := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [ENNReal.tsum_mul_left, hsum_ν₂, mul_one]
        _ = ENNReal.ofReal (((catastropheTupleSet N M_max S).card : ℝ) * (1 / (m : ℝ)) ^ N) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hreal : P.real E ≤ ((catastropheTupleSet N M_max S).card : ℝ) * (1 / (m : ℝ)) ^ N := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ennreal).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hcard :
        ((catastropheTupleSet N M_max S).card : ℝ) * (1 / (m : ℝ)) ^ N ≤
          (1 / (m : ℝ)) ^ N * Real.exp S := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (card_catastropheTupleSet_le_exp N M_max S) (by positivity)
    exact hreal.trans hcard

/-! ### Section 4: Combined Block Bound `P_{1r}` (`cimart.tex:378-437, 554-563`) -/

/-- **Combined block probability bound (`cimart.tex:378-437, 554-563`)**: For `0 ≤ s₀ ≤ s₁ ≤ s₂`,
`1 ≤ m`, `N : ℕ`, `S : ℝ`, `u ∈ (0, 1)`, and `r > 0`, the probability that `ξ` hits `{0, ..., m}`
on `[s₀, s₁]` and remains strictly above `m` throughout `[s₁, s₂]` is bounded by the sum of the
`ν₁` upper-tail bound, the `ν₂` lower-tail bound, and the catastrophe-block bound. -/
theorem prob_stay_above_block_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (S : ℝ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    P.real {ω | (∃ t ∈ Icc s₀ s₁, M.xi t ω ≤ m) ∧ (∀ t ∈ Icc s₁ s₂, m < M.xi t ω)} ≤
      Real.exp ((alpha * lam / (lam + mu) * (s₂ - s₀)) * (Real.exp r - 1) - r * S) +
        Real.exp (-(alpha * mu / (lam + mu) * (s₂ - s₁)) * (1 - u) - (N : ℝ) * Real.log u) +
        (1 / (m : ℝ)) ^ N * Real.exp S := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  let E₁ : Set Ω := {ω | S ≤ ((M.ν₁ s₂ ω - M.ν₁ s₀ ω : ℕ) : ℝ)}
  let E₂ : Set Ω := {ω | ((M.ν₂ s₂ ω - M.ν₂ s₁ ω : ℕ) : ℝ) ≤ (N : ℝ)}
  let E₃ : Set Ω :=
    {ω | (∀ t ∈ Icc s₁ s₂, m < M.xi t ω) ∧ N ≤ M.ν₂ s₂ ω - M.ν₂ s₁ ω ∧
      (∑ k ∈ Finset.Ioc (M.ν₂ s₁ ω) (M.ν₂ s₂ ω), M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ S}
  have hsub :
      {ω | (∃ t ∈ Icc s₀ s₁, M.xi t ω ≤ m) ∧ (∀ t ∈ Icc s₁ s₂, m < M.xi t ω)} ⊆
        (E₁ ∪ E₂) ∪ E₃ := by
    intro ω ⟨hlo, hhi⟩
    by_cases h1 : S ≤ ((M.ν₁ s₂ ω - M.ν₁ s₀ ω : ℕ) : ℝ)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : N ≤ M.ν₂ s₂ ω - M.ν₂ s₁ ω
      · refine Or.inr ⟨hhi, h2, ?_⟩
        have hlt_int :=
          sum_zeta_Ioc_lt_of_exists_le_and_forall_gt M hs₀ hs₀₁ hs₁₂ hm hlo hhi
        have hlt_real :
            (∑ k ∈ Finset.Ioc (M.ν₂ s₁ ω) (M.ν₂ s₂ ω), M.ζ k (M.preState 0 k ω) ω : ℝ) <
              ((M.ν₁ s₂ ω - M.ν₁ s₀ ω : ℕ) : ℝ) := by
          exact_mod_cast hlt_int
        linarith [not_le.mp h1]
      · refine Or.inl (Or.inr ?_)
        change ((M.ν₂ s₂ ω - M.ν₂ s₁ ω : ℕ) : ℝ) ≤ (N : ℝ)
        exact_mod_cast (not_le.mp h2).le
  have hlm_pos : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have h1_bound :
      P.real E₁ ≤
        Real.exp ((alpha * lam / (lam + mu) * (s₂ - s₀)) * (Real.exp r - 1) - r * S) := by
    have h := poisson_upper_tail_le_exp (M.hasLaw_ν₁_sub hs₀ (hs₀₁.trans hs₁₂)) hr S
    have hnn : 0 ≤ alpha * lam / (lam + mu) * (s₂ - s₀) :=
      mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.lam_pos).le hlm_pos.le)
        (sub_nonneg.mpr (hs₀₁.trans hs₁₂))
    simpa [E₁, Real.coe_toNNReal _ hnn] using h
  have h2_bound :
      P.real E₂ ≤
        Real.exp (-(alpha * mu / (lam + mu) * (s₂ - s₁)) * (1 - u) - (N : ℝ) * Real.log u) := by
    have h := lemma_5_4_poisson_lower_tail (M.hasLaw_ν₂_sub (hs₀.trans hs₀₁) hs₁₂) hu (N : ℝ)
    have hnn : 0 ≤ alpha * mu / (lam + mu) * (s₂ - s₁) :=
      mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.mu_pos).le hlm_pos.le)
        (sub_nonneg.mpr hs₁₂)
    simpa [E₂, Real.coe_toNNReal _ hnn] using h
  have h3_bound : P.real E₃ ≤ (1 / (m : ℝ)) ^ N * Real.exp S :=
    prob_catastrophe_block_le M (hs₀.trans hs₀₁) hm N S
  have hunion :
      P.real {ω | (∃ t ∈ Icc s₀ s₁, M.xi t ω ≤ m) ∧ (∀ t ∈ Icc s₁ s₂, m < M.xi t ω)} ≤
        P.real E₁ + P.real E₂ + P.real E₃ :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le (E₁ ∪ E₂) E₃).trans
        (add_le_add (measureReal_union_le E₁ E₂) le_rfl))
  linarith

/-! ### Section 5: Shared Variational Lower-Bound Tail Lemma (`cimart.tex:662-680`) -/

/-- Distributivity of positive real multiplication over `EReal` addition when one summand is
finite. -/
private theorem ereal_mul_add_coe {r : ℝ} (hr : 0 < r) (u : EReal) (v : ℝ) :
    (r : EReal) * (u + (v : EReal)) = (r : EReal) * u + ((r * v : ℝ) : EReal) := by
  induction u using EReal.rec with
  | bot =>
    simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hr)]
  | top =>
    rw [EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hr), EReal.top_add_coe]
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

/-- Nonnegativity of the Poisson relative-entropy rate `x * log (x * (lam + mu) / (alpha * lam * c))
- x + alpha * lam * c / (lam + mu)` for `x > 0`. -/
private theorem poissonIncrementRate_real_nonneg {alpha lam mu c x : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c) (hx : 0 < x) :
    0 ≤ x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x +
      alpha * lam * c / (lam + mu) := by
  have hlm : 0 < lam + mu := by linarith
  set u : ℝ := alpha * lam * c / (x * (lam + mu))
  have hu : 0 < u := by positivity
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have hinv : Real.log (x * (lam + mu) / (alpha * lam * c)) = -Real.log u := by
    dsimp only [u]
    rw [← Real.log_inv, inv_div]
  have hxu : x * u = alpha * lam * c / (lam + mu) := by
    dsimp only [u]
    field_simp [hx.ne', hlm.ne']
  have hmul : 0 ≤ x * (u - 1 - Real.log u) := mul_nonneg hx.le (by linarith)
  rw [hinv]
  linarith

/-- Continuity at `x > 0` yields `⨅ y ∈ Ioi x, poissonIncrementRate alpha lam mu c y ≤
poissonIncrementRate alpha lam mu c x`. -/
private theorem iInf_Ioi_poissonIncrementRate_le {alpha lam mu c x : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c) (hx : 0 < x) :
    (⨅ y ∈ Ioi x, poissonIncrementRate alpha lam mu c y) ≤
      poissonIncrementRate alpha lam mu c x := by
  have hlm : 0 < lam + mu := by linarith
  let f : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal
      (y * Real.log (y * (lam + mu) / (alpha * lam * c)) - y + alpha * lam * c / (lam + mu))
  have hf_cont : ContinuousAt f x := by
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    refine (((continuousAt_id.mul (ContinuousAt.log (by fun_prop) ?_)).sub continuousAt_id).add
      continuousAt_const)
    exact (div_pos (mul_pos hx hlm) (mul_pos (mul_pos halpha hlam) hc)).ne'
  have htend :
      Tendsto (fun ε : ℝ ↦ poissonIncrementRate alpha lam mu c (x + ε))
        (𝓝[>] 0) (𝓝 (poissonIncrementRate alpha lam mu c x)) := by
    have hshift : Tendsto (fun ε : ℝ ↦ f (x + ε)) (𝓝[>] 0) (𝓝 (f x)) := by
      have hc0 : Continuous (fun ε : ℝ ↦ x + ε) := by fun_prop
      exact (hf_cont.tendsto.comp (by simpa using hc0.tendsto 0)).mono_left nhdsWithin_le_nhds
    have hfx : f x = poissonIncrementRate alpha lam mu c x :=
      (poissonIncrementRate_of_nonneg alpha lam mu c hx.le).symm
    rw [hfx] at hshift
    refine hshift.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (poissonIncrementRate_of_nonneg alpha lam mu c (by linarith)).symm
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact iInf₂_le (x + ε) (by simp [hε])

/-- **Shared variational lower-bound tail lemma (`cimart.tex:662-680`)**: For any `c > 0`, `x > 0`,
and scaling `φ(T) → ∞` with `c * φ(T) ≤ T` eventually,
`liminf_{T → ∞} (1 / φ(T)) ln P(ξ_T(1) ≥ x) ≥ -(x ln(x(λ+μ)/(αλc)) - x + αc)`. -/
theorem liminf_xi_tail_ge_variational [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu)
    {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hcφ : ∀ᶠ T : ℝ in atTop, c * φ T ≤ T) {x : ℝ} (hx : 0 < x) :
    -(ENNReal.ofReal
        (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c) : EReal) ≤
      liminf (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let Y : ℝ → Ω → ℝ := fun T ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T
  have hY_meas : ∀ T : ℝ, Measurable (Y T) := fun T ↦
    (measurable_from_nat.comp
      ((M.measurable_ν₁ T).sub (M.measurable_ν₁ (T - c * φ T)))).div_const (φ T)
  have hldp := (lemma_5_3_poisson_increment_hasLDP M hc hφ hcφ).lower_bound (Ioi x) isOpen_Ioi
  have hldp_x :
      -(poissonIncrementRate alpha lam mu c x : EReal) ≤
        liminf (fun T : ℝ ↦
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P {ω | x < Y T ω})) atTop := by
    have hinf_le :
        -(poissonIncrementRate alpha lam mu c x : EReal) ≤
          -((⨅ y ∈ Ioi x, poissonIncrementRate alpha lam mu c y : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (iInf_Ioi_poissonIncrementRate_le M.alpha_pos M.lam_pos M.mu_pos hc hx))
    refine hinf_le.trans ?_
    have heq :
        (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P.map (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T)
              (Ioi x))) =
          (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x < Y T ω})) := by
      funext T
      rw [Measure.map_apply (hY_meas T) isOpen_Ioi.measurableSet]
      rfl
    rw [← heq]
    exact hldp
  let C : ℝ := -(alpha * mu * c / (lam + mu))
  have hpoint :
      ∀ᶠ T : ℝ in atTop,
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x < Y T ω}) + (C : EReal) ≤
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω}) := by
    filter_upwards [hφ.eventually_gt_atTop 0, hcφ] with T hφT hcφT
    have hs : 0 ≤ T - c * φ T := sub_nonneg.mpr hcφT
    have hst : T - c * φ T ≤ T := sub_le_self T (mul_pos hc hφT).le
    have hsub :
        {ω | x < Y T ω} ∩ {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0} ⊆
          {ω | x ≤ M.xiScaled φ T 1 ω} := by
      intro ω ⟨h1, h2⟩
      have h2' : M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0 := h2
      have hν₂_le : M.ν₂ (T - c * φ T) ω ≤ M.ν₂ T ω := M.ν₂_mono ω hst
      have hν₂_eq : M.ν₂ T ω = M.ν₂ (T - c * φ T) ω := by omega
      have hxi := M.xiFrom_eq_add_nu1_sub_of_nu2_eq 0 hs hst ω hν₂_eq
      have hle_nat : M.ν₁ T ω - M.ν₁ (T - c * φ T) ω ≤ M.xiFrom 0 T ω := by omega
      have hle_real : Y T ω ≤ M.xiScaled φ T 1 ω := by
        rw [M.xiScaled_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hφT.le
      exact (lt_of_lt_of_le h1 hle_real).le
    have hind := M.indepFun_ν₁_sub_ν₂_sub hs hst
    have hA_meas :
        MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₁ T ω - M.ν₁ (T - c * φ T) ω)
          inferInstance] {ω | x < Y T ω} :=
      ⟨{n : ℕ | x < (n : ℝ) / φ T}, MeasurableSet.of_discrete, rfl⟩
    have hB_meas :
        MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₂ T ω - M.ν₂ (T - c * φ T) ω)
          inferInstance] {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0} :=
      ⟨{0}, measurableSet_singleton 0, rfl⟩
    have hfac :
        P ({ω | x < Y T ω} ∩ {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0}) =
          P {ω | x < Y T ω} * P {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0} :=
      hind.meas_inter hA_meas hB_meas
    let β₂ : ℝ≥0 := Real.toNNReal (alpha * mu / (lam + mu) * (T - (T - c * φ T)))
    have hlaw₂ := M.hasLaw_ν₂_sub hs hst
    have hprob0 :
        P {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0} =
          ENNReal.ofReal (Real.exp (-(β₂ : ℝ))) := by
      have hm_sub : Measurable (fun ω ↦ M.ν₂ T ω - M.ν₂ (T - c * φ T) ω) :=
        (M.measurable_ν₂ T).sub (M.measurable_ν₂ (T - c * φ T))
      have hmap :
          P {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0} = poissonMeasure β₂ {0} := by
        rw [← hlaw₂.map_eq, Measure.map_apply hm_sub (measurableSet_singleton 0)]
        rfl
      rw [hmap, poissonMeasure_singleton]
      simp
    have hβ₂_coe : (β₂ : ℝ) = alpha * mu * c / (lam + mu) * φ T := by
      dsimp only [β₂]
      rw [sub_sub_cancel, Real.coe_toNNReal]
      · ring
      · exact mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.mu_pos).le hlm.le)
          (mul_pos hc hφT).le
    have hinv_pos : 0 < (invNormSpeed φ T : ℝ) := by
      simp [invNormSpeed_apply, hφT]
    have hinv_eq : (invNormSpeed φ T : ℝ) = (φ T)⁻¹ := by
      simp [invNormSpeed_apply, Real.coe_toNNReal _ hφT.le]
    have hmul_C : (invNormSpeed φ T : ℝ) * (-(β₂ : ℝ)) = C := by
      rw [hinv_eq, hβ₂_coe]
      dsimp only [C]
      field_simp [hφT.ne', hlm.ne']
    have hlog_prod :
        ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P ({ω | x < Y T ω} ∩ {ω | M.ν₂ T ω - M.ν₂ (T - c * φ T) ω = 0})) =
          ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x < Y T ω}) + (C : EReal) := by
      rw [hfac, ENNReal.log_mul_add, hprob0, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        Real.log_exp, ereal_mul_add_coe hinv_pos, hmul_C]
    rw [← hlog_prod]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (by exact_mod_cast (invNormSpeed φ T).coe_nonneg)
  have hsum_liminf :
      -(poissonIncrementRate alpha lam mu c x : EReal) + (C : EReal) ≤
        liminf (fun T : ℝ ↦
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
    have h1 :
        liminf (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x < Y T ω}))
            atTop + liminf (fun _ : ℝ ↦ (C : EReal)) atTop ≤
          liminf (fun T : ℝ ↦
            ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x < Y T ω}) + (C : EReal))
            atTop :=
      EReal.le_liminf_add
    rw [liminf_const] at h1
    exact (add_le_add hldp_x le_rfl).trans (h1.trans (liminf_le_liminf hpoint))
  refine le_trans ?_ hsum_liminf
  have hA_nonneg :
      0 ≤ x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * lam * c / (lam + mu) :=
    poissonIncrementRate_real_nonneg M.alpha_pos M.lam_pos M.mu_pos hc hx
  have hB_nonneg : 0 ≤ alpha * mu * c / (lam + mu) :=
    div_nonneg (mul_nonneg (mul_nonneg M.alpha_pos.le M.mu_pos.le) hc.le) hlm.le
  have hAB_eq :
      (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * lam * c / (lam + mu)) +
        alpha * mu * c / (lam + mu) =
        x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c := by
    have hsum : alpha * lam * c / (lam + mu) + alpha * mu * c / (lam + mu) = alpha * c := by
      field_simp [hlm.ne']
    linarith
  rw [poissonIncrementRate_of_nonneg alpha lam mu c hx.le, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left hA_nonneg, max_eq_left (by linarith [hAB_eq]),
    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [C]
  linarith [hAB_eq]

/-! ### Section 6: Shared Joint Upper-Tail and Lower-Tail Poisson Bound -/

/-- **Shared joint upper-tail and lower-tail Poisson bound**: For `c > 0`, `φ(T) → ∞`, a time
function `s(T) ∈ [0, T]` with `(T - s(T)) / φ(T) → c`, any `y v : ℝ`, and `u ∈ (0, 1)`,
the scaled logarithmic `limsup` of
`P(ν₁(T) - ν₁(s(T)) ≥ y φ(T), ν₂(T) - ν₂(s(T)) ≤ v φ(T))` is at most
`-linearRateReal alpha lam mu (1 / c) y + (alpha * mu * c / (lam + mu)) * u - v * Real.log u`. -/
theorem limsup_poisson_upper_and_lower_tail_le [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {c : ℝ} (hc : 0 < c) (y : ℝ) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    {s : ℝ → ℝ} (hs : ∀ᶠ T : ℝ in atTop, 0 ≤ s T ∧ s T ≤ T)
    (hsc : Tendsto (fun T : ℝ ↦ (T - s T) / φ T) atTop (𝓝 c))
    (v : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P ({ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (s T) ω : ℝ)} ∩
          {ω | (M.ν₂ T ω - M.ν₂ (s T) ω : ℝ) ≤ v * φ T}))) atTop ≤
      ((-linearRateReal alpha lam mu (1 / c) y +
        (alpha * mu * c / (lam + mu)) * u - v * Real.log u : ℝ) : EReal) := by
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have hkey : ∀ r : ℝ, 0 < r →
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P ({ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (s T) ω : ℝ)} ∩
            {ω | (M.ν₂ T ω - M.ν₂ (s T) ω : ℝ) ≤ v * φ T}))) atTop ≤
        (((alpha * lam * c / (lam + mu)) * (Real.exp r - 1) - r * y -
          (alpha * mu * c / (lam + mu)) * (1 - u) - v * Real.log u : ℝ) : EReal) := by
    intro r hr
    let E : ℝ → ℝ := fun T ↦
      (alpha * lam / (lam + mu) * ((T - s T) / φ T)) * (Real.exp r - 1) - r * y -
        (alpha * mu / (lam + mu) * ((T - s T) / φ T)) * (1 - u) - v * Real.log u
    have hE_tend :
        Tendsto E atTop
          (𝓝 ((alpha * lam * c / (lam + mu)) * (Real.exp r - 1) - r * y -
            (alpha * mu * c / (lam + mu)) * (1 - u) - v * Real.log u)) := by
      have h1 :
          Tendsto (fun T : ℝ ↦
            (alpha * lam / (lam + mu) * ((T - s T) / φ T)) * (Real.exp r - 1) - r * y -
              (alpha * mu / (lam + mu) * ((T - s T) / φ T)) * (1 - u) - v * Real.log u)
            atTop
            (𝓝 ((alpha * lam / (lam + mu) * c) * (Real.exp r - 1) - r * y -
              (alpha * mu / (lam + mu) * c) * (1 - u) - v * Real.log u)) :=
        ((((hsc.const_mul _).mul_const _).sub_const _).sub
          ((hsc.const_mul _).mul_const _)).sub_const _
      have heq1 : alpha * lam / (lam + mu) * c = alpha * lam * c / (lam + mu) := by ring
      have heq2 : alpha * mu / (lam + mu) * c = alpha * mu * c / (lam + mu) := by ring
      simpa only [E, heq1, heq2] using h1
    have hpoint :
        ∀ᶠ T : ℝ in atTop,
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P ({ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (s T) ω : ℝ)} ∩
              {ω | (M.ν₂ T ω - M.ν₂ (s T) ω : ℝ) ≤ v * φ T})) ≤ (E T : EReal) := by
      filter_upwards [hφ.eventually_gt_atTop 0, hs] with T hφT ⟨hs0, hst⟩
      have hA_eq :
          {ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (s T) ω : ℝ)} =
            {ω | y * φ T ≤ ((M.ν₁ T ω - M.ν₁ (s T) ω : ℕ) : ℝ)} := by
        ext ω
        simp only [mem_ofPred_eq, Nat.cast_sub (M.ν₁_mono ω hst)]
      have hB_eq :
          {ω | (M.ν₂ T ω - M.ν₂ (s T) ω : ℝ) ≤ v * φ T} =
            {ω | ((M.ν₂ T ω - M.ν₂ (s T) ω : ℕ) : ℝ) ≤ v * φ T} := by
        ext ω
        simp only [mem_ofPred_eq, Nat.cast_sub (M.ν₂_mono ω hst)]
      rw [hA_eq, hB_eq]
      have hind := M.indepFun_ν₁_sub_ν₂_sub hs0 hst
      have hA_meas :
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₁ T ω - M.ν₁ (s T) ω)
            inferInstance] {ω | y * φ T ≤ ((M.ν₁ T ω - M.ν₁ (s T) ω : ℕ) : ℝ)} :=
        ⟨{n : ℕ | y * φ T ≤ (n : ℝ)}, MeasurableSet.of_discrete, rfl⟩
      have hB_meas :
          MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₂ T ω - M.ν₂ (s T) ω)
            inferInstance] {ω | ((M.ν₂ T ω - M.ν₂ (s T) ω : ℕ) : ℝ) ≤ v * φ T} :=
        ⟨{n : ℕ | (n : ℝ) ≤ v * φ T}, MeasurableSet.of_discrete, rfl⟩
      rw [hind.meas_inter hA_meas hB_meas]
      have h1 := poisson_upper_tail_le_exp_ennreal (M.hasLaw_ν₁_sub hs0 hst) hr (y * φ T)
      have h2 := lemma_5_4_poisson_lower_tail_ennreal (M.hasLaw_ν₂_sub hs0 hst) hu (v * φ T)
      have hnn1 : 0 ≤ alpha * lam / (lam + mu) * (T - s T) :=
        mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.lam_pos).le hlm.le) (sub_nonneg.mpr hst)
      have hnn2 : 0 ≤ alpha * mu / (lam + mu) * (T - s T) :=
        mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.mu_pos).le hlm.le) (sub_nonneg.mpr hst)
      rw [Real.coe_toNNReal _ hnn1] at h1
      rw [Real.coe_toNNReal _ hnn2] at h2
      have hprod :
          P {ω | y * φ T ≤ ((M.ν₁ T ω - M.ν₁ (s T) ω : ℕ) : ℝ)} *
              P {ω | ((M.ν₂ T ω - M.ν₂ (s T) ω : ℕ) : ℝ) ≤ v * φ T} ≤
            ENNReal.ofReal (Real.exp (φ T * E T)) := by
        refine (mul_le_mul' h1 h2).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_))
        dsimp only [E]
        field_simp [hφT.ne', hlm.ne']
        ring
      have hlog :
          ENNReal.log (P {ω | y * φ T ≤ ((M.ν₁ T ω - M.ν₁ (s T) ω : ℕ) : ℝ)} *
              P {ω | ((M.ν₂ T ω - M.ν₂ (s T) ω : ℕ) : ℝ) ≤ v * φ T}) ≤
            ((φ T * E T : ℝ) : EReal) := by
        refine (ENNReal.log_monotone hprod).trans_eq ?_
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      refine (mul_le_mul_of_nonneg_left hlog
        (by exact_mod_cast (invNormSpeed φ T).coe_nonneg)).trans_eq ?_
      rw [← EReal.coe_mul]
      congr 1
      simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hφT.le]
      field_simp [hφT.ne']
    exact (limsup_le_limsup hpoint).trans_eq (EReal.tendsto_coe.mpr hE_tend).limsup_eq
  rw [linearRateReal_def]
  have hdiv_inv : alpha / (1 / c) = alpha * c := by field_simp [hc.ne']
  rw [hdiv_inv]
  split_ifs with hy_lt
  · have hr_pos : 0 < Real.log ((lam + mu) / lam) :=
      Real.log_pos ((one_lt_div M.lam_pos).mpr (by linarith [M.mu_pos]))
    refine (hkey (Real.log ((lam + mu) / lam)) hr_pos).trans_eq ?_
    congr 1
    rw [Real.exp_log (div_pos hlm M.lam_pos)]
    field_simp [M.lam_pos.ne', hlm.ne']
    ring
  · have hy_ge : alpha * c ≤ y := not_lt.mp hy_lt
    have harg_gt : 1 < y * (lam + mu) / (alpha * lam * c) := by
      rw [one_lt_div (mul_pos (mul_pos M.alpha_pos M.lam_pos) hc)]
      have hlt : alpha * lam * c < alpha * c * (lam + mu) := by
        nlinarith [mul_pos M.alpha_pos hc, M.mu_pos]
      nlinarith
    have hr_pos : 0 < Real.log (y * (lam + mu) / (alpha * lam * c)) := Real.log_pos harg_gt
    refine (hkey (Real.log (y * (lam + mu) / (alpha * lam * c))) hr_pos).trans_eq ?_
    congr 1
    rw [Real.exp_log (zero_lt_one.trans harg_gt)]
    have hlog_eq : 1 / c * y * (lam + mu) / (alpha * lam) =
        y * (lam + mu) / (alpha * lam * c) := by
      field_simp [hc.ne', M.alpha_pos.ne', M.lam_pos.ne']
    rw [hlog_eq]
    field_simp [M.alpha_pos.ne', M.lam_pos.ne', hlm.ne', hc.ne']
    ring

end Papers.arxiv_2411_19255
