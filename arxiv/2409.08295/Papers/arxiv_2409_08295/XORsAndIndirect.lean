module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kořenek, Pavel Sanda, Jaroslav
   Hlinka, "Higher order definition of causality by optimally conditioned transfer entropy",
   arXiv:2409.08295 (v2), https://arxiv.org/abs/2409.08295v2, DOI:
   https://doi.org/10.1103/PhysRevE.111.L042302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08295.Defs

/-!
# Hybrid XOR and Indirect Mediator System (`arXiv:2409.08295v2`)

Formalization of the multi-variable hybrid synergistic-and-mediated system
(`main.tex` lines 163–187, `Fig. \ref{fig:XORsAndIndir}`) from
Kořenek, Sanda, and Hlinka, *Higher order definition of causality by optimally conditioned
transfer entropy* (`arXiv:2409.08295v2`, `Phys. Rev. E` 111, L042302, 2025).

## Main declarations

- `Papers.arxiv_2409_08295.HybridSpace` and `Papers.arxiv_2409_08295.hybridMeasure`:
  Product Bernoulli sample space `(Fin p → Bool) × (Fin (n - p) → Bool)` and uniform product
  probability measure for $X_1, \ldots, X_p, \mathcal{E}_{p+1}, \ldots, \mathcal{E}_n
  \stackrel{\mathrm{iid}}{\sim} \mathrm{Be}(0.5)$.
- `Papers.arxiv_2409_08295.hybridVar`, `Papers.arxiv_2409_08295.hybridTarget`, and
  `Papers.arxiv_2409_08295.mediatorSet`: Candidate sources $X_1, \ldots, X_n$, target
  $Y = \sum_{k=2}^p \mathrm{XOR}(X_1, X_k) + \sum_{k=p+1}^n X_k$, and mediator set
  $\{X_{p+1}, \ldots, X_n\}$.
- `Papers.arxiv_2409_08295.hybrid_condMutualInfo_mediators_eq_zero`:
  $I(X_1; Y \mid X_{p+1}, \ldots, X_n) = 0$.
- `Papers.arxiv_2409_08295.hybrid_condMutualInfo_pos_of_ne_mediators`:
  $I(X_1; Y \mid X_S) > 0$ for every $S \subseteq \mathbf{X} \setminus \{X_1\}$ with
  $S \neq \{X_{p+1}, \ldots, X_n\}$.
- `Papers.arxiv_2409_08295.hybrid_mutualInfo_X1_Y_pos`,
  `Papers.arxiv_2409_08295.hybrid_pairwiseTE_X1_Y_pos`,
  `Papers.arxiv_2409_08295.hybrid_octe_X1_Y_eq_zero`, and
  `Papers.arxiv_2409_08295.hybrid_not_hasCausalEffect_X1`:
  $I(X_1; Y) > 0$ and $\mathrm{TE}_{X_1 \to Y} > 0$, whereas $\mathrm{OCTE}_{\{X_1\} \to Y} = 0$
  and $\{X_1\}$ has no unaccountable causal effect on $Y$.
- `Papers.arxiv_2409_08295.hybrid_hasCausalEffect_xor_pair`,
  `Papers.arxiv_2409_08295.hybrid_hasCausalEffect_mediator`, and
  `Papers.arxiv_2409_08295.hybrid_witness_two_three`:
  Every XOR pair $\{X_1, X_k\}$ ($2 \le k \le p$) and every mediator singleton $\{X_m\}$
  ($p + 1 \le m \le n$) has an unaccountable causal effect on $Y$, instantiated concretely at
  $(p, n) = (2, 3)$.

## Source correspondence

- Hybrid XOR + mediator equations: `main.tex` lines 163–170.
- Vanishing and positivity of conditional mutual informations, OCTE, and causal hypergraph
  edges: `main.tex` lines 176–187 and `Fig. \ref{fig:XORsAndIndir}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2409_08295

section Definitions

/-- Product Bernoulli sample space `(Fin p → Bool) × (Fin (n - p) → Bool)` carrying
independent fair coins `(X₁, …, Xₚ)` and `(ℰ_{p+1}, …, ℰₙ)`. -/
abbrev HybridSpace (p n : ℕ) : Type :=
  (Fin p → Bool) × (Fin (n - p) → Bool)

/-- Uniform product probability measure on `HybridSpace p n` corresponding to
$X_1, \ldots, X_p, \mathcal{E}_{p+1}, \ldots, \mathcal{E}_n \stackrel{\mathrm{iid}}{\sim}
\mathrm{Be}(0.5)$. -/
@[expose] def hybridMeasure (p n : ℕ) : Measure (HybridSpace p n) :=
  (Measure.pi fun _ : Fin p ↦ uniformBoolMeasure).prod
    (Measure.pi fun _ : Fin (n - p) ↦ uniformBoolMeasure)

/-- Definitional unfolding of `hybridMeasure`. -/
lemma hybridMeasure_def (p n : ℕ) :
    hybridMeasure p n =
      (Measure.pi fun _ : Fin p ↦ uniformBoolMeasure).prod
        (Measure.pi fun _ : Fin (n - p) ↦ uniformBoolMeasure) := rfl

instance instIsProbabilityMeasure_hybridMeasure (p n : ℕ) :
    IsProbabilityMeasure (hybridMeasure p n) := by
  rw [hybridMeasure_def]
  infer_instance

/-- Candidate source random variables $X_1, \ldots, X_n$ indexed by `k : Fin n` (0-based):
for `k < p`, $X_{k+1} \in \{0, 1\}$; for `p ≤ k`, $X_{k+1} = X_1 + \mathcal{E}_{k+1}
\in \{0, 1, 2\}$. -/
@[expose] def hybridVar (p n : ℕ) (k : Fin n) (ω : HybridSpace p n) : ℕ :=
  if hk : k.1 < p then
    (ω.1 ⟨k.1, hk⟩).toNat
  else if hp : 0 < p then
    (ω.1 ⟨0, hp⟩).toNat + (ω.2 ⟨k.1 - p, by omega⟩).toNat
  else 0

/-- Evaluation of `hybridVar` on a direct source index `k.1 < p`. -/
@[simp, grind =]
lemma hybridVar_of_lt {p n : ℕ} (k : Fin n) (hk : k.1 < p) (ω : HybridSpace p n) :
    hybridVar p n k ω = (ω.1 ⟨k.1, hk⟩).toNat := by
  simp only [hybridVar]
  split_ifs
  rfl

/-- Evaluation of `hybridVar` on a mediated index `p ≤ k.1` when `0 < p`. -/
@[simp, grind =]
lemma hybridVar_of_ge {p n : ℕ} (hp : 0 < p) (k : Fin n) (hk : p ≤ k.1)
    (ω : HybridSpace p n) :
    hybridVar p n k ω = (ω.1 ⟨0, hp⟩).toNat + (ω.2 ⟨k.1 - p, by omega⟩).toNat := by
  simp only [hybridVar]
  split_ifs
  · omega
  · rfl

/-- Target variable $Y = \sum_{k=2}^p \mathrm{XOR}(X_1, X_k) + \sum_{k=p+1}^n X_k$
(0-based indices `1 ≤ k < p` and `m : Fin (n - p)`). -/
@[expose] def hybridTarget (p n : ℕ) (ω : HybridSpace p n) : ℕ :=
  if hp : 0 < p then
    ((Finset.Ico 1 p).attach.sum fun k ↦
      (Bool.xor (ω.1 ⟨0, hp⟩) (ω.1 ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)).toNat) +
    ∑ m : Fin (n - p), ((ω.1 ⟨0, hp⟩).toNat + (ω.2 m).toNat)
  else 0

/-- Evaluation of `hybridTarget` when `0 < p`. -/
lemma hybridTarget_apply {p n : ℕ} (hp : 0 < p) (ω : HybridSpace p n) :
    hybridTarget p n ω =
      ((Finset.Ico 1 p).attach.sum fun k ↦
        (Bool.xor (ω.1 ⟨0, hp⟩) (ω.1 ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)).toNat) +
      ∑ m : Fin (n - p), ((ω.1 ⟨0, hp⟩).toNat + (ω.2 m).toNat) := by
  simp only [hybridTarget]
  split_ifs
  rfl

/-- Index set $\{p, \ldots, n - 1\} \subseteq \mathrm{Fin}\ n$ of mediating variables
$X_{p+1}, \ldots, X_n$. -/
@[expose] def mediatorSet (p n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ p ≤ k.1

/-- Membership characterization for `mediatorSet`. -/
@[simp, grind =]
lemma mem_mediatorSet_iff (p n : ℕ) (k : Fin n) :
    k ∈ mediatorSet p n ↔ p ≤ k.1 := by
  simp [mediatorSet]

end Definitions

section Helpers

private lemma hybridMeasure_singleton {p n : ℕ} (hpn : p ≤ n) (ω : HybridSpace p n) :
    hybridMeasure p n {ω} = (2⁻¹ : ℝ≥0∞) ^ n := by
  rcases ω with ⟨x, e⟩
  have hset : ({(x, e)} : Set (HybridSpace p n)) = ({x} : Set _) ×ˢ ({e} : Set _) :=
    Set.singleton_prod_singleton.symm
  rw [hybridMeasure_def, hset, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  simp only [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, Nat.add_sub_of_le hpn]

private lemma hybridMeasure_pos_of_mem {p n : ℕ} (hpn : p ≤ n) {E : Set (HybridSpace p n)}
    {ω : HybridSpace p n} (hω : ω ∈ E) :
    0 < hybridMeasure p n E := by
  calc (0 : ℝ≥0∞)
    _ < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (by norm_num) n
    _ = hybridMeasure p n {ω} := (hybridMeasure_singleton hpn ω).symm
    _ ≤ hybridMeasure p n E := measure_mono (Set.singleton_subset_iff.mpr hω)

private lemma condMutualInfoRV_pos_of_witness
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    {A : Set α} (hA : MeasurableSet A) {B : Set β} (hB : MeasurableSet B) (w₀ : γ)
    (hne : P (U ⁻¹' A ∩ V ⁻¹' B ∩ W ⁻¹' {w₀}) * P (W ⁻¹' {w₀}) ≠
      P (U ⁻¹' A ∩ W ⁻¹' {w₀}) * P (V ⁻¹' B ∩ W ⁻¹' {w₀})) :
    0 < condMutualInfoRV U V W P := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hne ?_
  rw [condMutualInfoRV_def] at h0
  let f_ρ : Ω → γ × (α × β) := fun ω ↦ (W ω, (U ω, V ω))
  set ρ : Measure (γ × (α × β)) := P.map f_ρ
  have hm_ρ : Measurable f_ρ := hW.prodMk (hU.prodMk hV)
  have hae : (fun z ↦ mutualInfo (ρ.condKernel z)) =ᵐ[ρ.fst] 0 :=
    (lintegral_eq_zero_iff (measurable_of_countable _)).1 h0
  have hfst : ρ.fst = P.map W :=
    Measure.fst_map_prodMk₀ hW.aemeasurable (hU.prodMk hV).aemeasurable
  by_cases hw₀ : P (W ⁻¹' {w₀}) = 0
  · have hUW0 : P (U ⁻¹' A ∩ W ⁻¹' {w₀}) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans hw₀.le)
    simp [hw₀, hUW0]
  · have hfst_w₀ : ρ.fst {w₀} ≠ 0 := by
      rw [hfst, Measure.map_apply hW (measurableSet_singleton w₀)]
      exact hw₀
    have hmi_w₀ : mutualInfo (ρ.condKernel w₀) = 0 := by
      by_contra hmi_ne
      have hsub : ({w₀} : Set γ) ⊆ {z | mutualInfo (ρ.condKernel z) ≠ 0} :=
        Set.singleton_subset_iff.mpr hmi_ne
      exact hfst_w₀
        (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (ae_iff.1 hae).le))
    have hprod_w₀ : ρ.condKernel w₀ = (ρ.condKernel w₀).fst.prod (ρ.condKernel w₀).snd :=
      (mutualInfo_eq_zero_iff).1 hmi_w₀
    have hslice : ∀ {S : Set (α × β)}, MeasurableSet S →
        ρ ({w₀} ×ˢ S) = ρ.condKernel w₀ S * ρ.fst {w₀} := by
      intro S hS
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      rw [Measure.compProd_apply ((measurableSet_singleton w₀).prod hS)]
      have hfn : (fun z : γ ↦ ρ.condKernel z (Prod.mk z ⁻¹' ({w₀} ×ˢ S))) =
          ({w₀} : Set γ).indicator (fun z ↦ ρ.condKernel z S) := by
        ext z
        by_cases hz : z = w₀
        · subst hz
          simp
        · simp [hz]
      rw [hfn, lintegral_indicator (measurableSet_singleton w₀), lintegral_singleton]
    have h1 : P (U ⁻¹' A ∩ V ⁻¹' B ∩ W ⁻¹' {w₀}) =
        ((ρ.condKernel w₀).fst A * (ρ.condKernel w₀).snd B) * ρ.fst {w₀} := by
      have hpre : f_ρ ⁻¹' ({w₀} ×ˢ (A ×ˢ B)) = U ⁻¹' A ∩ V ⁻¹' B ∩ W ⁻¹' {w₀} := by
        ext ω
        simp [f_ρ, and_comm]
      rw [← hpre, ← Measure.map_apply hm_ρ ((measurableSet_singleton w₀).prod (hA.prod hB)),
        hslice (hA.prod hB), hprod_w₀, Measure.prod_prod, Measure.fst_prod, Measure.snd_prod]
    have h2 : P (U ⁻¹' A ∩ W ⁻¹' {w₀}) = (ρ.condKernel w₀).fst A * ρ.fst {w₀} := by
      have hpre : f_ρ ⁻¹' ({w₀} ×ˢ (A ×ˢ Set.univ)) = U ⁻¹' A ∩ W ⁻¹' {w₀} := by
        ext ω
        simp [f_ρ, and_comm]
      rw [← hpre,
        ← Measure.map_apply hm_ρ ((measurableSet_singleton w₀).prod (hA.prod MeasurableSet.univ)),
        hslice (hA.prod MeasurableSet.univ), Measure.fst_apply hA, Set.prod_univ]
    have h3 : P (V ⁻¹' B ∩ W ⁻¹' {w₀}) = (ρ.condKernel w₀).snd B * ρ.fst {w₀} := by
      have hpre : f_ρ ⁻¹' ({w₀} ×ˢ (Set.univ ×ˢ B)) = V ⁻¹' B ∩ W ⁻¹' {w₀} := by
        ext ω
        simp [f_ρ, and_comm]
      rw [← hpre,
        ← Measure.map_apply hm_ρ ((measurableSet_singleton w₀).prod (MeasurableSet.univ.prod hB)),
        hslice (MeasurableSet.univ.prod hB), Measure.snd_apply hB, Set.univ_prod]
    have h4 : P (W ⁻¹' {w₀}) = ρ.fst {w₀} := by
      rw [hfst, Measure.map_apply hW (measurableSet_singleton w₀)]
    rw [h1, h2, h3, h4]
    ring

private lemma condMutualInfoRV_pos_of_disjoint_fiber
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (u₀ : α) (v₀ : β) (w₀ : γ)
    (himp : ∀ ω : Ω, U ω = u₀ → W ω = w₀ → V ω ≠ v₀)
    (hpos₁ : 0 < P (U ⁻¹' {u₀} ∩ W ⁻¹' {w₀}))
    (hpos₂ : 0 < P (V ⁻¹' {v₀} ∩ W ⁻¹' {w₀})) :
    0 < condMutualInfoRV U V W P := by
  refine condMutualInfoRV_pos_of_witness hU hV hW
    (measurableSet_singleton u₀) (measurableSet_singleton v₀) w₀ ?_
  have hemp : (U ⁻¹' {u₀} ∩ V ⁻¹' {v₀} ∩ W ⁻¹' {w₀}) = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨hu, hv⟩ hw
    exact himp ω hu hw hv
  rw [hemp, measure_empty, zero_mul]
  exact (ENNReal.mul_pos hpos₁.ne' hpos₂.ne').ne

private lemma hybrid_indepFun_xor_base {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    (fun ω : HybridSpace p n ↦ fun j : Fin (p - 1) ↦
      Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1 + 1, by omega⟩)) ⟂ᵢ[hybridMeasure p n]
    (fun ω : HybridSpace p n ↦ (ω.1 ⟨0, by omega⟩, ω.2)) := by
  let N : HybridSpace p n → (Fin (p - 1) → Bool) := fun ω j ↦
    Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1 + 1, by omega⟩)
  let U : HybridSpace p n → Bool × (Fin (n - p) → Bool) := fun ω ↦
    (ω.1 ⟨0, by omega⟩, ω.2)
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  refine Measure.ext_of_singleton fun q ↦ ?_
  rcases q with ⟨z, b₀, e⟩
  let inv : (Fin (p - 1) → Bool) × (Bool × (Fin (n - p) → Bool)) → HybridSpace p n :=
    fun r ↦
      (fun k : Fin p ↦ if hk : k.1 = 0 then r.2.1 else Bool.xor r.2.1 (r.1 ⟨k.1 - 1, by omega⟩),
       r.2.2)
  have hpre_pair : (fun ω : HybridSpace p n ↦ (N ω, U ω)) ⁻¹' {(z, (b₀, e))} =
      {inv (z, (b₀, e))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, N, U, inv]
    constructor
    · rintro ⟨hz, hb, he⟩
      refine Prod.ext (funext fun k ↦ ?_) he
      dsimp only
      split_ifs with hk
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk0, hb]
      · have hzk := congrFun hz ⟨k.1 - 1, by omega⟩
        dsimp only at hzk
        have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin p) = k := Fin.ext (by dsimp only; omega)
        rw [hk_eq, hb] at hzk
        rw [← hzk, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · rintro rfl
      refine ⟨funext fun j ↦ ?_, ?_, rfl⟩
      · dsimp only
        have h0 : (0 : ℕ) = 0 := rfl
        have hj : ¬ j.1 + 1 = 0 := by omega
        rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h0)),
          dite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
        simp
      · simp
  have hpre_N : N ⁻¹' {z} =
      Set.range fun u : Bool × (Fin (n - p) → Bool) ↦ inv (z, u) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, N, inv]
    constructor
    · intro hz
      refine ⟨(ω.1 ⟨0, by omega⟩, ω.2), Prod.ext (funext fun k ↦ ?_) rfl⟩
      dsimp only
      split_ifs with hk
      · exact congrArg ω.1 (Fin.ext hk.symm)
      · have hzk := congrFun hz ⟨k.1 - 1, by omega⟩
        dsimp only at hzk
        have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin p) = k := Fin.ext (by dsimp only; omega)
        rw [hk_eq] at hzk
        rw [← hzk, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · rintro ⟨⟨b, e'⟩, rfl⟩
      funext j
      dsimp only
      have h0 : (0 : ℕ) = 0 := rfl
      have hj : ¬ j.1 + 1 = 0 := by omega
      rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h0)),
        dite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
      simp
  have hpre_U : U ⁻¹' {(b₀, e)} =
      Set.range fun z' : Fin (p - 1) → Bool ↦ inv (z', (b₀, e)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_range, U, inv]
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨fun j : Fin (p - 1) ↦ Bool.xor b₀ (ω.1 ⟨j.1 + 1, by omega⟩),
        Prod.ext (funext fun k ↦ ?_) he.symm⟩
      dsimp only
      split_ifs with hk
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk0, hb]
      · have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin p) = k := Fin.ext (by dsimp only; omega)
        rw [hk_eq, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · rintro ⟨z', rfl⟩
      refine ⟨?_, rfl⟩
      simp
  have hinv_inj : Function.Injective inv := by
    intro r₁ r₂ h
    have heq2 : r₁.2.2 = r₂.2.2 := congrArg (Prod.snd : HybridSpace p n → _) h
    have hb_eq : r₁.2.1 = r₂.2.1 := by
      have h0 := congrFun (congrArg (Prod.fst : HybridSpace p n → _) h) ⟨0, by omega⟩
      simpa [inv] using h0
    have hz_eq : r₁.1 = r₂.1 := by
      funext j
      have hj := congrFun (congrArg (Prod.fst : HybridSpace p n → _) h) ⟨j.1 + 1, by omega⟩
      have hne : ¬ j.1 + 1 = 0 := by omega
      simp only [inv, dite_eq_right_iff.mpr (fun h0 ↦ False.elim (hne h0)), hb_eq] at hj
      have hj' := congrArg (Bool.xor r₂.2.1) hj
      simpa [← Bool.xor_assoc] using hj'
    exact Prod.ext hz_eq (Prod.ext hb_eq heq2)
  have h_range_meas : ∀ {ι : Type} [Fintype ι] (f : ι → HybridSpace p n),
      Function.Injective f →
      hybridMeasure p n (Set.range f) = (Fintype.card ι : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
    intro ι _ f hf
    rw [Set.range_eq_iUnion,
      measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr (hf.ne hij))
        (fun _ ↦ measurableSet_singleton _)]
    simp [hybridMeasure_singleton hpn.le]
  have h_inj1 : Function.Injective (fun u : Bool × (Fin (n - p) → Bool) ↦ inv (z, u)) :=
    fun u₁ u₂ h ↦ (Prod.mk.inj (hinv_inj h)).2
  have h_inj2 : Function.Injective (fun z' : Fin (p - 1) → Bool ↦ inv (z', (b₀, e))) :=
    fun z₁ z₂ h ↦ (Prod.mk.inj (hinv_inj h)).1
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre_pair,
    hybridMeasure_singleton hpn.le, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre_N,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre_U,
    h_range_meas _ h_inj1, h_range_meas _ h_inj2]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp1 : p - 1 + (1 + (n - p)) = n := by omega
  calc (2⁻¹ : ℝ≥0∞) ^ n
    _ = ((2 : ℝ≥0∞) * 2⁻¹) ^ n * (2⁻¹ : ℝ≥0∞) ^ n := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    _ = (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ (n + n) := by
          rw [mul_pow, mul_assoc, ← pow_add]
    _ = (2 : ℝ≥0∞) ^ (p - 1 + (1 + (n - p))) * (2⁻¹ : ℝ≥0∞) ^ (n + n) := by rw [hp1]
    _ = 2 * (2 : ℝ≥0∞) ^ (n - p) * (2⁻¹ : ℝ≥0∞) ^ n *
          ((2 : ℝ≥0∞) ^ (p - 1) * (2⁻¹ : ℝ≥0∞) ^ n) := by
          rw [pow_add, pow_add, pow_one, pow_add]
          ring

private lemma hybridTarget_eq_comp {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    hybridTarget p n = fun ω : HybridSpace p n ↦
      (∑ j : Fin (p - 1), (Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1 + 1, by omega⟩)).toNat) +
      (∑ m : mediatorSet p n, subFamily (hybridVar p n) (mediatorSet p n) ω m) := by
  funext ω
  rw [hybridTarget_apply (by omega)]
  congr 1
  · refine Finset.sum_nbij'
      (fun k : {x // x ∈ Finset.Ico 1 p} ↦
        (⟨k.1 - 1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩ : Fin (p - 1)))
      (fun j : Fin (p - 1) ↦ ⟨j.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_attach _ _
    · intro k _
      have hk1 := (Finset.mem_Ico.mp k.2).1
      exact Subtype.ext (by dsimp only; omega)
    · intro j _; exact Fin.ext (by dsimp only; omega)
    · intro k _
      have hk1 := (Finset.mem_Ico.mp k.2).1
      have hk2 := (Finset.mem_Ico.mp k.2).2
      have hidx : (⟨k.1, hk2⟩ : Fin p) = ⟨k.1 - 1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
  · refine Finset.sum_nbij'
      (fun m : Fin (n - p) ↦
        (⟨⟨p + m.1, by omega⟩,
          (mem_mediatorSet_iff p n ⟨p + m.1, by omega⟩).mpr
            (by dsimp only; omega)⟩ : mediatorSet p n))
      (fun k : mediatorSet p n ↦ ⟨k.1.1 - p, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_univ _
    · intro k _; exact Finset.mem_univ _
    · intro m _; exact Fin.ext (by dsimp only; omega)
    · intro k _
      have hk := (mem_mediatorSet_iff p n k.1).mp k.2
      exact Subtype.ext (Fin.ext (by dsimp only; omega))
    · intro m _
      simp only [subFamily_apply]
      rw [hybridVar_of_ge (by omega) ⟨p + m.1, by omega⟩ (by dsimp only; omega)]
      have hm_eq : (⟨p + m.1 - p, by omega⟩ : Fin (n - p)) = m :=
        Fin.ext (by dsimp only; omega)
      rw [hm_eq]

private lemma sum_mediatorSet_indicator_eq {p n : ℕ} (hpn : p < n) (S : Finset (Fin n)) :
    (∑ m : Fin (n - p), (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat) =
      (S.filter fun k : Fin n ↦ p ≤ k.1).card := by
  have hsum : (∑ m : Fin (n - p), (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat) =
      (Finset.univ.filter fun m : Fin (n - p) ↦ ⟨p + m.1, by omega⟩ ∈ S).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : ⟨p + m.1, by omega⟩ ∈ S <;> simp [hm]
  rw [hsum]
  refine Finset.card_bij
    (fun (m : Fin (n - p)) (_ : m ∈ Finset.univ.filter fun m : Fin (n - p) ↦
      ⟨p + m.1, by omega⟩ ∈ S) ↦ (⟨p + m.1, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨hm, by omega⟩
  · intro m₁ _ m₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro k hk
    simp only [Finset.mem_filter] at hk
    refine ⟨⟨k.1 - p, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    have hk_eq : (⟨p + (k.1 - p), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
    simpa [hk_eq] using hk.1

private lemma mediator_sum_ge_of_eq {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n)
    {S : Finset (Fin n)} {ω : HybridSpace p n}
    (hW : ∀ m : Fin (n - p), ⟨p + m.1, by omega⟩ ∈ S →
      hybridVar p n ⟨p + m.1, by omega⟩ ω = 1) :
    (S.filter fun k : Fin n ↦ p ≤ k.1).card ≤
      ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) := by
  rw [← sum_mediatorSet_indicator_eq hpn S]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hm : ⟨p + m.1, by omega⟩ ∈ S
  · have hWm := hW m hm
    rw [hybridVar_of_ge (by omega) ⟨p + m.1, by omega⟩ (by dsimp only; omega)] at hWm
    have hm_eq : (⟨p + m.1 - p, by omega⟩ : Fin (n - p)) = m := Fin.ext (by dsimp only; omega)
    rw [hm_eq] at hWm
    simp [hm, hWm]
  · simp [hm]

private lemma mediator_sum_ge_succ_of_eq {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n)
    {S : Finset (Fin n)} {ω : HybridSpace p n} (mIdx : Fin (n - p))
    (hmIdx_not : ⟨p + mIdx.1, by omega⟩ ∉ S)
    (hmIdx_ge1 : 1 ≤ (ω.1 ⟨0, by omega⟩).toNat + (ω.2 mIdx).toNat)
    (hW : ∀ m : Fin (n - p), ⟨p + m.1, by omega⟩ ∈ S →
      hybridVar p n ⟨p + m.1, by omega⟩ ω = 1) :
    (S.filter fun k : Fin n ↦ p ≤ k.1).card + 1 ≤
      ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m : Fin (n - p) ↦ ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat))
    (Finset.mem_univ mIdx)
  have hrest : (S.filter fun k : Fin n ↦ p ≤ k.1).card ≤
      ∑ m ∈ Finset.univ.erase mIdx, ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) := by
    calc (S.filter fun k : Fin n ↦ p ≤ k.1).card
      _ = ∑ m : Fin (n - p), (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat :=
            (sum_mediatorSet_indicator_eq hpn S).symm
      _ = (decide (⟨p + mIdx.1, by omega⟩ ∈ S)).toNat +
            ∑ m ∈ Finset.univ.erase mIdx, (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat :=
            (Finset.add_sum_erase Finset.univ
              (fun m : Fin (n - p) ↦ (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat)
              (Finset.mem_univ mIdx)).symm
      _ = ∑ m ∈ Finset.univ.erase mIdx, (decide (⟨p + m.1, by omega⟩ ∈ S)).toNat := by
            rw [decide_eq_false hmIdx_not, Bool.toNat_false, zero_add]
      _ ≤ ∑ m ∈ Finset.univ.erase mIdx, ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            by_cases hm : ⟨p + m.1, by omega⟩ ∈ S
            · have hWm := hW m hm
              rw [hybridVar_of_ge (by omega) ⟨p + m.1, by omega⟩ (by dsimp only; omega)] at hWm
              have hm_eq : (⟨p + m.1 - p, by omega⟩ : Fin (n - p)) = m :=
                Fin.ext (by dsimp only; omega)
              rw [hm_eq] at hWm
              simp [hm, hWm]
            · simp [hm]
  omega

end Helpers

section MainTheorems

/-- When conditioning on the complete mediator set $\{X_{p+1}, \ldots, X_n\}$, the conditional
mutual information between $X_1$ and $Y$ vanishes: $I(X_1; Y \mid X_{p+1}, \ldots, X_n) = 0$
(`main.tex` line 176). -/
theorem hybrid_condMutualInfo_mediators_eq_zero {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    condMutualInfoRV (hybridVar p n ⟨0, by omega⟩) (hybridTarget p n)
      (subFamily (hybridVar p n) (mediatorSet p n)) (hybridMeasure p n) = 0 := by
  let A : HybridSpace p n → ℕ := hybridVar p n ⟨0, by omega⟩
  let B : HybridSpace p n → (mediatorSet p n → ℕ) :=
    subFamily (hybridVar p n) (mediatorSet p n)
  let N : HybridSpace p n → (Fin (p - 1) → Bool) := fun ω j ↦
    Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1 + 1, by omega⟩)
  let g : (mediatorSet p n → ℕ) × (Fin (p - 1) → Bool) → ℕ := fun q ↦
    (∑ j : Fin (p - 1), (q.2 j).toNat) + (∑ m : mediatorSet p n, q.1 m)
  let h : Bool × (Fin (n - p) → Bool) → ℕ × (mediatorSet p n → ℕ) := fun u ↦
    (u.1.toNat, fun m ↦ u.1.toNat + (u.2 ⟨m.1.1 - p, by omega⟩).toNat)
  have hY_eq : hybridTarget p n = fun ω ↦ g (B ω, N ω) := hybridTarget_eq_comp hp hpn
  have hAB_eq : (fun ω : HybridSpace p n ↦ (A ω, B ω)) =
      h ∘ (fun ω : HybridSpace p n ↦ (ω.1 ⟨0, by omega⟩, ω.2)) := by
    funext ω
    refine Prod.ext ?_ (funext fun m ↦ ?_)
    · simp only [A, h, Function.comp_apply]
      rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)]
    · simp only [B, h, subFamily_apply, Function.comp_apply]
      rw [hybridVar_of_ge (by omega) m.1 ((mem_mediatorSet_iff p n m.1).mp m.2)]
  have hind : N ⟂ᵢ[hybridMeasure p n] fun ω ↦ (A ω, B ω) := by
    rw [hAB_eq]
    exact (hybrid_indepFun_xor_base hp hpn).comp measurable_id (by fun_prop)
  rw [hY_eq]
  exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) hind

/-- For every conditioning subset $S \subseteq \mathbf{X} \setminus \{X_1\}$ distinct from
$\{X_{p+1}, \ldots, X_n\}$, the conditional mutual information $I(X_1; Y \mid X_S)$ is strictly
positive (`main.tex` lines 176–187). -/
theorem hybrid_condMutualInfo_pos_of_ne_mediators {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n)
    {S : Finset (Fin n)} (hS_sub : S ⊆ Finset.univ.erase ⟨0, by omega⟩)
    (hS_ne : S ≠ mediatorSet p n) :
    0 < condMutualInfoRV (hybridVar p n ⟨0, by omega⟩) (hybridTarget p n)
      (subFamily (hybridVar p n) S) (hybridMeasure p n) := by
  let w₀ : S → ℕ := fun i ↦ if i.1.1 < p then 0 else 1
  let ymin : ℕ := (S.filter fun k : Fin n ↦ p ≤ k.1).card
  let ω₀ : HybridSpace p n := (fun _ ↦ false, fun m ↦ decide (⟨p + m.1, by omega⟩ ∈ S))
  let ω₁ : HybridSpace p n := (fun k ↦ decide (k.1 = 0), fun _ ↦ false)
  have hW₀ : subFamily (hybridVar p n) S ω₀ = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]; rfl
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]
      have hi_eq : (⟨p + (i.1.1 - p), by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp only; omega)
      simp [ω₀, hi_eq, i.2]
  have hY₀ : hybridTarget p n ω₀ = ymin := by
    rw [hybridTarget_apply (by omega)]
    have hxor0 : ((Finset.Ico 1 p).attach.sum fun k ↦
        (Bool.xor (ω₀.1 ⟨0, by omega⟩) (ω₀.1 ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)).toNat) = 0 := by
      simp [ω₀]
    rw [hxor0, zero_add]
    simpa [ω₀, ymin] using sum_mediatorSet_indicator_eq hpn S
  have hW₁ : subFamily (hybridVar p n) S ω₁ = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    have hi_ne0 : i.1.1 ≠ 0 := by
      intro h0
      have hi0 : i.1 = ⟨0, by omega⟩ := Fin.ext h0
      exact (Finset.mem_erase.mp (hS_sub i.2)).1 hi0
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]; simp [ω₁, hi_ne0]
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]; simp [ω₁]
  have hU₁ : hybridVar p n ⟨0, by omega⟩ ω₁ = 1 := by
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)]; simp [ω₁]
  have himp : ∀ ω : HybridSpace p n,
      hybridVar p n ⟨0, by omega⟩ ω = 1 →
      subFamily (hybridVar p n) S ω = w₀ →
      hybridTarget p n ω ≠ ymin := by
    intro ω hU hW hY
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)] at hU
    have hx₀ : ω.1 ⟨0, by omega⟩ = true := by
      cases hval : ω.1 ⟨0, by omega⟩ <;> simp [hval] at hU ⊢
    have hW_med : ∀ m : Fin (n - p), ⟨p + m.1, by omega⟩ ∈ S →
        hybridVar p n ⟨p + m.1, by omega⟩ ω = 1 := by
      intro m hm
      have hWi := congrFun hW ⟨⟨p + m.1, by omega⟩, hm⟩
      simpa [subFamily_apply, w₀, show ¬ p + m.1 < p by omega] using hWi
    have hmed_ge : ymin ≤ ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) :=
      mediator_sum_ge_of_eq hp hpn hW_med
    rw [hybridTarget_apply (by omega)] at hY
    by_cases hex : ∃ j ∈ S, j.1 < p
    · rcases hex with ⟨j, hjS, hjp⟩
      have hj_ne0 : j.1 ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp (hS_sub hjS)).1 (Fin.ext h0)
      have hWj := congrFun hW ⟨j, hjS⟩
      simp only [subFamily_apply, w₀] at hWj
      split_ifs at hWj
      rw [hybridVar_of_lt j hjp] at hWj
      have hxj : ω.1 ⟨j.1, hjp⟩ = false := by
        cases hval : ω.1 ⟨j.1, hjp⟩ <;> simp [hval] at hWj ⊢
      have hj_ico : j.1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hjp⟩
      have h1_le : 1 ≤ (Finset.Ico 1 p).attach.sum fun k ↦
          (Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)).toNat := by
        have hterm := Finset.single_le_sum
          (f := fun k : {x // x ∈ Finset.Ico 1 p} ↦
            (Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)).toNat)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach (Finset.Ico 1 p) ⟨j.1, hj_ico⟩)
        simpa [hx₀, hxj] using hterm
      omega
    · push Not at hex
      have hsub_med : S ⊆ mediatorSet p n := fun j hj ↦
        (mem_mediatorSet_iff p n j).mpr (hex j hj)
      have hnot_sub : ¬ mediatorSet p n ⊆ S := fun hsub ↦
        hS_ne (Finset.Subset.antisymm hsub_med hsub)
      rcases Finset.not_subset.mp hnot_sub with ⟨m₀, hm₀_med, hm₀_notS⟩
      have hm₀_ge : p ≤ m₀.1 := (mem_mediatorSet_iff p n m₀).mp hm₀_med
      let mIdx : Fin (n - p) := ⟨m₀.1 - p, by omega⟩
      have hmIdx_not : ⟨p + mIdx.1, by omega⟩ ∉ S := by
        have hm_eq : (⟨p + mIdx.1, by omega⟩ : Fin n) = m₀ := Fin.ext (by dsimp only [mIdx]; omega)
        rwa [hm_eq]
      have hmIdx_ge1 : 1 ≤ (ω.1 ⟨0, by omega⟩).toNat + (ω.2 mIdx).toNat := by
        simp [hx₀]
      have hmed_strict : ymin + 1 ≤
          ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) :=
        mediator_sum_ge_succ_of_eq hp hpn mIdx hmIdx_not hmIdx_ge1 hW_med
      omega
  exact condMutualInfoRV_pos_of_disjoint_fiber (by fun_prop) (by fun_prop) (by fun_prop)
    1 ymin w₀ himp
    (hybridMeasure_pos_of_mem hpn.le ⟨hU₁, hW₁⟩)
    (hybridMeasure_pos_of_mem hpn.le ⟨hY₀, hW₀⟩)

/-- Unconditioned mutual information $I(X_1; Y) > 0$ (`main.tex` line 176). -/
theorem hybrid_mutualInfo_X1_Y_pos {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    0 < mutualInfoRV (hybridVar p n ⟨0, by omega⟩) (hybridTarget p n)
      (hybridMeasure p n) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hind : (hybridVar p n ⟨0, by omega⟩) ⟂ᵢ[hybridMeasure p n] (hybridTarget p n) :=
    (mutualInfoRV_eq_zero_iff_indepFun (by fun_prop) (by fun_prop)).1 h0
  have hmeas_eq := hind.measure_inter_preimage_eq_mul (s := {1}) (t := {0})
    (measurableSet_singleton 1) (measurableSet_singleton 0)
  let ω₀ : HybridSpace p n := (fun _ ↦ false, fun _ ↦ false)
  let ω₁ : HybridSpace p n := (fun k ↦ decide (k.1 = 0), fun _ ↦ false)
  have hU₀ : hybridVar p n ⟨0, by omega⟩ ω₀ = 0 := by
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)]; rfl
  have hY₀ : hybridTarget p n ω₀ = 0 := by
    rw [hybridTarget_apply (by omega)]
    simp [ω₀]
  have hU₁ : hybridVar p n ⟨0, by omega⟩ ω₁ = 1 := by
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)]; simp [ω₁]
  have hemp : (hybridVar p n ⟨0, by omega⟩ ⁻¹' {1} ∩ hybridTarget p n ⁻¹' {0}) = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hU hY
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)] at hU
    have hx₀ : ω.1 ⟨0, by omega⟩ = true := by
      cases hval : ω.1 ⟨0, by omega⟩ <;> simp [hval] at hU ⊢
    rw [hybridTarget_apply (by omega)] at hY
    have hmed_pos : 1 ≤ ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) := by
      have hterm := Finset.single_le_sum
        (f := fun m : Fin (n - p) ↦ ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - p)))
      simp only [hx₀, Bool.toNat_true] at hterm hY
      omega
    omega
  rw [hemp, measure_empty] at hmeas_eq
  have hpos1 : 0 < hybridMeasure p n (hybridVar p n ⟨0, by omega⟩ ⁻¹' {1}) :=
    hybridMeasure_pos_of_mem hpn.le hU₁
  have hpos2 : 0 < hybridMeasure p n (hybridTarget p n ⁻¹' {0}) :=
    hybridMeasure_pos_of_mem hpn.le hY₀
  exact (ENNReal.mul_pos hpos1.ne' hpos2.ne').ne' hmeas_eq.symm

/-- Classical pairwise transfer entropy $\mathrm{TE}_{X_1 \to Y} =
I(X_1; Y \mid \mathbf{X} \setminus \{X_1\}) > 0$ (`main.tex` line 176). -/
theorem hybrid_pairwiseTE_X1_Y_pos {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    0 < pairwiseTE (hybridVar p n) (hybridTarget p n) (hybridMeasure p n) ⟨0, by omega⟩ := by
  rw [pairwiseTE_def, multivariateTE_def]
  have huniv : (Finset.univ : Finset (Fin n)) \ {⟨0, by omega⟩} =
      Finset.univ.erase ⟨0, by omega⟩ := by
    ext k; simp
  have hne : Finset.univ.erase (⟨0, by omega⟩ : Fin n) ≠ mediatorSet p n := by
    intro heq
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Finset.mem_univ _⟩
    rw [heq, mem_mediatorSet_iff] at hmem
    dsimp at hmem
    omega
  have hpos := hybrid_condMutualInfo_pos_of_ne_mediators hp hpn Finset.Subset.rfl hne
  rw [← huniv] at hpos
  let S₀ : Finset (Fin n) := {⟨0, by omega⟩}
  let Srest : Finset (Fin n) := Finset.univ \ S₀
  let f : (S₀ → ℕ) × (Srest → ℕ) → ℕ :=
    fun q ↦ q.1 ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩
  have hcomp : (fun ω : HybridSpace p n ↦
      f (subFamily (hybridVar p n) S₀ ω, subFamily (hybridVar p n) Srest ω)) =
      hybridVar p n ⟨0, by omega⟩ := rfl
  refine hpos.trans_le ?_
  change condMutualInfoRV (hybridVar p n ⟨0, by omega⟩) (hybridTarget p n)
      (subFamily (hybridVar p n) Srest) (hybridMeasure p n) ≤
    condMutualInfoRV (subFamily (hybridVar p n) S₀) (hybridTarget p n)
      (subFamily (hybridVar p n) Srest) (hybridMeasure p n)
  rw [← hcomp]
  exact condMutualInfoRV_comp_left_le
    (aemeasurable_subFamily (fun k ↦ (measurable_of_countable _).aemeasurable) S₀)
    (measurable_of_countable _).aemeasurable
    (aemeasurable_subFamily (fun k ↦ (measurable_of_countable _).aemeasurable) Srest)
    (measurable_of_countable _)

/-- Optimally conditioned transfer entropy of $\{X_1\}$ vanishes:
$\mathrm{OCTE}_{\{X_1\} \to Y} = 0$ (`main.tex` line 176). -/
theorem hybrid_octe_X1_Y_eq_zero {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    octe (hybridVar p n) (hybridTarget p n) (hybridMeasure p n) {⟨0, by omega⟩} = 0 := by
  rw [octe_def, ← nonpos_iff_eq_zero]
  have hmed_mem : mediatorSet p n ∈
      ((Finset.univ : Finset (Fin n)) \ {⟨0, by omega⟩}).powerset := by
    rw [Finset.mem_powerset]
    intro k hk
    have hk_ge : p ≤ k.1 := (mem_mediatorSet_iff p n k).mp hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    intro hk0
    have : k.1 = 0 := congrArg Fin.val hk0
    omega
  refine (biInf_le _ hmed_mem).trans ?_
  let f : ℕ × (mediatorSet p n → ℕ) → ({⟨0, by omega⟩} : Finset (Fin n)) → ℕ :=
    fun q _ ↦ q.1
  have hcomp : (fun ω : HybridSpace p n ↦
      f (hybridVar p n ⟨0, by omega⟩ ω, subFamily (hybridVar p n) (mediatorSet p n) ω)) =
      subFamily (hybridVar p n) {⟨0, by omega⟩} := by
    funext ω i
    have hi0 : i.1 = ⟨0, by omega⟩ := Finset.mem_singleton.mp i.2
    simp [f, subFamily_apply, hi0]
  rw [← hcomp]
  exact (condMutualInfoRV_comp_left_le (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)).trans_eq (hybrid_condMutualInfo_mediators_eq_zero hp hpn)

/-- Singleton $\{X_1\}$ has no unaccountable causal effect on $Y$ (`main.tex` lines 176–195). -/
theorem hybrid_not_hasCausalEffect_X1 {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    ¬ HasCausalEffect (hybridVar p n) (hybridTarget p n) (hybridMeasure p n) {⟨0, by omega⟩} := by
  rw [hasCausalEffect_iff]
  intro h
  have hmed_sub : mediatorSet p n ⊆ (Finset.univ : Finset (Fin n)) \ {⟨0, by omega⟩} := by
    intro k hk
    have hk_ge : p ≤ k.1 := (mem_mediatorSet_iff p n k).mp hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    intro hk0
    have : k.1 = 0 := congrArg Fin.val hk0
    omega
  have hpos := h (mediatorSet p n) hmed_sub
  let f : ℕ × (mediatorSet p n → ℕ) → ({⟨0, by omega⟩} : Finset (Fin n)) → ℕ :=
    fun q _ ↦ q.1
  have hcomp : (fun ω : HybridSpace p n ↦
      f (hybridVar p n ⟨0, by omega⟩ ω, subFamily (hybridVar p n) (mediatorSet p n) ω)) =
      subFamily (hybridVar p n) {⟨0, by omega⟩} := by
    funext ω i
    have hi0 : i.1 = ⟨0, by omega⟩ := Finset.mem_singleton.mp i.2
    simp [f, subFamily_apply, hi0]
  have hle : condMutualInfoRV (subFamily (hybridVar p n) {⟨0, by omega⟩}) (hybridTarget p n)
      (subFamily (hybridVar p n) (mediatorSet p n)) (hybridMeasure p n) ≤ 0 := by
    rw [← hcomp]
    exact (condMutualInfoRV_comp_left_le (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).trans_eq (hybrid_condMutualInfo_mediators_eq_zero hp hpn)
  exact not_lt_of_ge hle hpos

/-- Every XOR pair $\{X_1, X_k\}$ with $2 \le k \le p$ has an unaccountable causal effect on $Y$
(`main.tex` lines 176–187, `Fig. \ref{fig:XORsAndIndir}`). -/
theorem hybrid_hasCausalEffect_xor_pair {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n)
    (k : Fin n) (hk₁ : 1 ≤ k.1) (hkp : k.1 < p) :
    HasCausalEffect (hybridVar p n) (hybridTarget p n) (hybridMeasure p n)
      {⟨0, by omega⟩, k} := by
  rw [hasCausalEffect_iff]
  intro S hS
  let I : Finset (Fin n) := {⟨0, by omega⟩, k}
  have h0_notS : (⟨0, by omega⟩ : Fin n) ∉ S := fun hm ↦
    (Finset.mem_sdiff.mp (hS hm)).2 (Finset.mem_insert_self _ _)
  have hk_notS : k ∉ S := fun hm ↦
    (Finset.mem_sdiff.mp (hS hm)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  let w₀ : S → ℕ := fun i ↦ if i.1.1 < p then 0 else 1
  let ymin : ℕ := (S.filter fun j : Fin n ↦ p ≤ j.1).card
  let x₀ : I → ℕ := fun i ↦ if i.1 = ⟨0, by omega⟩ then 0 else 1
  let ω_yes : HybridSpace p n :=
    (fun j : Fin p ↦ decide (j.1 = k.1), fun m : Fin (n - p) ↦ decide (⟨p + m.1, by omega⟩ ∈ S))
  let ω_no : HybridSpace p n :=
    (fun _ ↦ false, fun m : Fin (n - p) ↦ decide (⟨p + m.1, by omega⟩ ∈ S))
  have hU_yes : subFamily (hybridVar p n) I ω_yes = x₀ := by
    funext i
    simp only [subFamily_apply]
    rcases Finset.mem_insert.mp i.2 with hi0 | hik
    · rw [hi0, hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)]
      simp only [x₀, hi0, ite_true, ω_yes, decide_eq_false (by omega : ¬ (0 = k.1)),
        Bool.toNat_false]
    · have hik' : i.1 = k := Finset.mem_singleton.mp hik
      have hkne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hik', hybridVar_of_lt k hkp]
      simp [x₀, hik', ω_yes, hkne0]
  have hW_yes : subFamily (hybridVar p n) S ω_yes = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]
      have hne_k : i.1.1 ≠ k.1 := fun h ↦ hk_notS (by convert i.2; exact Fin.ext h.symm)
      simp [ω_yes, decide_eq_false hne_k]
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]
      have hi_eq : (⟨p + (i.1.1 - p), by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp only; omega)
      simp [ω_yes, decide_eq_false (by omega : ¬ (0 = k.1)), hi_eq, i.2]
  have hW_no : subFamily (hybridVar p n) S ω_no = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]; rfl
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]
      have hi_eq : (⟨p + (i.1.1 - p), by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp only; omega)
      simp [ω_no, hi_eq, i.2]
  have hY_no : hybridTarget p n ω_no = ymin := by
    rw [hybridTarget_apply (by omega)]
    have hxor0 : ((Finset.Ico 1 p).attach.sum fun j ↦
        (Bool.xor (ω_no.1 ⟨0, by omega⟩) (ω_no.1 ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)).toNat) = 0 := by
      simp [ω_no]
    rw [hxor0, zero_add]
    simpa [ω_no, ymin] using sum_mediatorSet_indicator_eq hpn S
  have himp : ∀ ω : HybridSpace p n,
      subFamily (hybridVar p n) I ω = x₀ →
      subFamily (hybridVar p n) S ω = w₀ →
      hybridTarget p n ω ≠ ymin := by
    intro ω hU hW hY
    have hU0 := congrFun hU ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩
    simp only [subFamily_apply] at hU0
    rw [hybridVar_of_lt ⟨0, by omega⟩ (by dsimp only; omega)] at hU0
    simp only [x₀, ite_true] at hU0
    have hx₀ : ω.1 ⟨0, by omega⟩ = false := by
      cases hval : ω.1 ⟨0, by omega⟩ <;> simp [hval] at hU0 ⊢
    have hUk := congrFun hU ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
    have hkne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [subFamily_apply, x₀, hkne0, ite_false] at hUk
    rw [hybridVar_of_lt k hkp] at hUk
    have hxk : ω.1 ⟨k.1, hkp⟩ = true := by
      cases hval : ω.1 ⟨k.1, hkp⟩ <;> simp [hval] at hUk ⊢
    have hk_ico : k.1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hk₁, hkp⟩
    have hxor_ge1 : 1 ≤ (Finset.Ico 1 p).attach.sum fun j ↦
        (Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)).toNat := by
      have hterm := Finset.single_le_sum
        (f := fun j : {x // x ∈ Finset.Ico 1 p} ↦
          (Bool.xor (ω.1 ⟨0, by omega⟩) (ω.1 ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach (Finset.Ico 1 p) ⟨k.1, hk_ico⟩)
      simpa [hx₀, hxk] using hterm
    have hW_med : ∀ m : Fin (n - p), ⟨p + m.1, by omega⟩ ∈ S →
        hybridVar p n ⟨p + m.1, by omega⟩ ω = 1 := by
      intro m hm
      have hWm := congrFun hW ⟨⟨p + m.1, by omega⟩, hm⟩
      simpa [subFamily_apply, w₀, show ¬ p + m.1 < p by omega] using hWm
    have hmed_ge : ymin ≤ ∑ m : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 m).toNat) :=
      mediator_sum_ge_of_eq hp hpn hW_med
    rw [hybridTarget_apply (by omega)] at hY
    omega
  exact condMutualInfoRV_pos_of_disjoint_fiber
    (measurable_subFamily (fun _ ↦ measurable_of_countable _) I)
    (measurable_of_countable _)
    (measurable_subFamily (fun _ ↦ measurable_of_countable _) S)
    x₀ ymin w₀ himp
    (hybridMeasure_pos_of_mem hpn.le ⟨hU_yes, hW_yes⟩)
    (hybridMeasure_pos_of_mem hpn.le ⟨hY_no, hW_no⟩)

/-- Every mediator singleton $\{X_m\}$ with $p + 1 \le m \le n$ has an unaccountable causal effect
on $Y$ (`main.tex` lines 176–187, `Fig. \ref{fig:XORsAndIndir}`). -/
theorem hybrid_hasCausalEffect_mediator {p n : ℕ} (hp : 2 ≤ p) (hpn : p < n)
    (m : Fin n) (hm : p ≤ m.1) :
    HasCausalEffect (hybridVar p n) (hybridTarget p n) (hybridMeasure p n) {m} := by
  rw [hasCausalEffect_iff]
  intro S hS
  have hm_notS : m ∉ S := fun hmem ↦
    (Finset.mem_sdiff.mp (hS hmem)).2 (Finset.mem_singleton_self m)
  let w₀ : S → ℕ := fun i ↦ if i.1.1 < p then 0 else 1
  let ymin : ℕ := (S.filter fun j : Fin n ↦ p ≤ j.1).card
  let x_pos : ({m} : Finset (Fin n)) → ℕ :=
    fun _ ↦ if (⟨0, by omega⟩ : Fin n) ∈ S then 1 else 2
  let ω_yes : HybridSpace p n :=
    (fun j : Fin p ↦ decide (j.1 = 0 ∧ (⟨0, by omega⟩ : Fin n) ∉ S),
     fun r : Fin (n - p) ↦
       decide (r.1 = m.1 - p ∨ ((⟨0, by omega⟩ : Fin n) ∈ S ∧ ⟨p + r.1, by omega⟩ ∈ S)))
  let ω_no : HybridSpace p n :=
    (fun _ ↦ false, fun r : Fin (n - p) ↦ decide (⟨p + r.1, by omega⟩ ∈ S))
  have hU_yes : subFamily (hybridVar p n) {m} ω_yes = x_pos := by
    funext i
    have him : i.1 = m := Finset.mem_singleton.mp i.2
    simp only [subFamily_apply, x_pos, him]
    rw [hybridVar_of_ge (by omega) m hm]
    by_cases h0S : (⟨0, by omega⟩ : Fin n) ∈ S <;> simp [ω_yes, h0S]
  have hW_yes : subFamily (hybridVar p n) S ω_yes = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]
      by_cases hi0 : i.1.1 = 0
      · have hi_eq0 : i.1 = ⟨0, by omega⟩ := Fin.ext hi0
        have h0S : (⟨0, by omega⟩ : Fin n) ∈ S := hi_eq0 ▸ i.2
        simp [ω_yes, hi0, h0S]
      · simp [ω_yes, hi0]
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]
      have hi_eq : (⟨p + (i.1.1 - p), by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp only; omega)
      have hne_m : i.1.1 - p ≠ m.1 - p := by
        intro heq
        apply hm_notS
        have him : i.1 = m := Fin.ext (by omega)
        exact him ▸ i.2
      by_cases h0S : (⟨0, by omega⟩ : Fin n) ∈ S
      · simp [ω_yes, h0S, hne_m, hi_eq, i.2]
      · simp [ω_yes, h0S, hne_m]
  have hW_no : subFamily (hybridVar p n) S ω_no = w₀ := by
    funext i
    simp only [subFamily_apply, w₀]
    split_ifs with hi
    · rw [hybridVar_of_lt i.1 hi]; rfl
    · rw [hybridVar_of_ge (by omega) i.1 (Nat.not_lt.mp hi)]
      have hi_eq : (⟨p + (i.1.1 - p), by omega⟩ : Fin n) = i.1 := Fin.ext (by dsimp only; omega)
      simp [ω_no, hi_eq, i.2]
  have hY_no : hybridTarget p n ω_no = ymin := by
    rw [hybridTarget_apply (by omega)]
    have hxor0 : ((Finset.Ico 1 p).attach.sum fun j ↦
        (Bool.xor (ω_no.1 ⟨0, by omega⟩) (ω_no.1 ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)).toNat) = 0 := by
      simp [ω_no]
    rw [hxor0, zero_add]
    simpa [ω_no, ymin] using sum_mediatorSet_indicator_eq hpn S
  have himp : ∀ ω : HybridSpace p n,
      subFamily (hybridVar p n) {m} ω = x_pos →
      subFamily (hybridVar p n) S ω = w₀ →
      hybridTarget p n ω ≠ ymin := by
    intro ω hU hW hY
    have hUm := congrFun hU ⟨m, Finset.mem_singleton_self m⟩
    simp only [subFamily_apply, x_pos] at hUm
    rw [hybridVar_of_ge (by omega) m hm] at hUm
    let mIdx : Fin (n - p) := ⟨m.1 - p, by omega⟩
    have hmIdx_not : ⟨p + mIdx.1, by omega⟩ ∉ S := by
      have hm_eq : (⟨p + mIdx.1, by omega⟩ : Fin n) = m := Fin.ext (by dsimp only [mIdx]; omega)
      rwa [hm_eq]
    have hmIdx_ge1 : 1 ≤ (ω.1 ⟨0, by omega⟩).toNat + (ω.2 mIdx).toNat := by
      change 1 ≤ (ω.1 ⟨0, by omega⟩).toNat + (ω.2 ⟨m.1 - p, by omega⟩).toNat
      rw [hUm]
      split_ifs <;> norm_num
    have hW_med : ∀ r : Fin (n - p), ⟨p + r.1, by omega⟩ ∈ S →
        hybridVar p n ⟨p + r.1, by omega⟩ ω = 1 := by
      intro r hr
      have hWr := congrFun hW ⟨⟨p + r.1, by omega⟩, hr⟩
      simpa [subFamily_apply, w₀, show ¬ p + r.1 < p by omega] using hWr
    have hmed_strict : ymin + 1 ≤
        ∑ r : Fin (n - p), ((ω.1 ⟨0, by omega⟩).toNat + (ω.2 r).toNat) :=
      mediator_sum_ge_succ_of_eq hp hpn mIdx hmIdx_not hmIdx_ge1 hW_med
    rw [hybridTarget_apply (by omega)] at hY
    omega
  exact condMutualInfoRV_pos_of_disjoint_fiber
    (measurable_subFamily (fun _ ↦ measurable_of_countable _) {m})
    (measurable_of_countable _)
    (measurable_subFamily (fun _ ↦ measurable_of_countable _) S)
    x_pos ymin w₀ himp
    (hybridMeasure_pos_of_mem hpn.le ⟨hU_yes, hW_yes⟩)
    (hybridMeasure_pos_of_mem hpn.le ⟨hY_no, hW_no⟩)

/-- Concrete instantiation at $(p, n) = (2, 3)$ verifying joint satisfiability of all system
hypotheses and causal hypergraph membership (`Fig. \ref{fig:XORsAndIndir}`). -/
theorem hybrid_witness_two_three :
    let G := causalHypergraph (Sum.inl : Fin 3 → Fin 3 ⊕ Unit) (Sum.inr ())
      (hybridVar 2 3) (hybridTarget 2 3) (hybridMeasure 2 3)
    HasCausalEffect (hybridVar 2 3) (hybridTarget 2 3) (hybridMeasure 2 3)
      {⟨0, by omega⟩, ⟨1, by omega⟩} ∧
    HasCausalEffect (hybridVar 2 3) (hybridTarget 2 3) (hybridMeasure 2 3)
      {⟨2, by omega⟩} ∧
    ¬ HasCausalEffect (hybridVar 2 3) (hybridTarget 2 3) (hybridMeasure 2 3)
      {⟨0, by omega⟩} ∧
    (Sum.inl '' ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin 3)), {Sum.inr ()}) ∈ G.edgeSet ∧
    (Sum.inl '' ({⟨2, by omega⟩} : Set (Fin 3)), {Sum.inr ()}) ∈ G.edgeSet ∧
    (Sum.inl '' ({⟨0, by omega⟩} : Set (Fin 3)), {Sum.inr ()}) ∉ G.edgeSet := by
  dsimp only
  have hp : 2 ≤ 2 := le_rfl
  have hpn : 2 < 3 := by omega
  have h01 := hybrid_hasCausalEffect_xor_pair hp hpn ⟨1, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
  have h2 := hybrid_hasCausalEffect_mediator hp hpn ⟨2, by omega⟩ (by dsimp only; omega)
  have h0 := hybrid_not_hasCausalEffect_X1 hp hpn
  refine ⟨h01, h2, h0, ?_, ?_, ?_⟩
  · rw [mem_causalHypergraph_edgeSet]
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, h01, ?_⟩
    simp [Finset.coe_insert, Finset.coe_singleton]
  · rw [mem_causalHypergraph_edgeSet]
    refine ⟨{⟨2, by omega⟩}, h2, ?_⟩
    simp [Finset.coe_singleton]
  · rw [mem_causalHypergraph_edgeSet]
    rintro ⟨I, hI, heq⟩
    have htail : Sum.inl '' (I : Set (Fin 3)) = Sum.inl '' ({⟨0, by omega⟩} : Set (Fin 3)) :=
      (Prod.mk.inj heq).1.symm
    have hI_eq : I = {⟨0, by omega⟩} := by
      ext k
      have hmem : (Sum.inl (β := Unit) k) ∈ (Sum.inl (β := Unit)) '' (I : Set (Fin 3)) ↔
          (Sum.inl (β := Unit) k) ∈ (Sum.inl (β := Unit)) '' ({⟨0, by omega⟩} : Set (Fin 3)) := by
        rw [htail]
      simpa [Sum.inl.injEq] using hmem
    exact h0 (hI_eq ▸ hI)

end MainTheorems

end Papers.arxiv_2409_08295
