module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15776.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact

/-!
# Computing the Maximal Amplification Factor via Generalized Fractional Programming

This module formalizes Section 3 of Blanco, González, and Gagrani, *Identifying Self-Amplifying
Hypergraph Structures through Mathematical Optimization* (`arXiv:2412.15776v2`), establishing
the optimization formulation of the Maximal Amplification Factor (MAF), sharpness of intensity
upper bounds, the parametric linear-programming procedure on compact upper-bounded intensity
regions, and its global linear convergence under standard Lean axioms.

## Main declarations

- `mafFeasibleSet`, `IsMAFProgramFeasible`, `mafProgramVal`, `mafProgramVal_eq_sSup_ampFactor`,
  `mafProgramVal_eq_maxAmpFactor`: normalized feasible region, epigraph program, and exact equality
  with `maxAmpFactor H' M` under entity self-sufficiency.
- `exists_selfSufficient_unattained_mafProgram`: 2-node, 2-arc self-sufficient hypergraph with MAF
  `2` unattained on `mafFeasibleSet`.
- `mafBoundedSet`, `mafBoundedSet_nonempty`, `continuous_inFlow`, `continuous_outFlow`,
  `isCompact_mafBoundedSet`, `mafBoundedOptVal`, `exists_isMaxOn_mafBoundedSet`: upper-bounded
  region `x_a ≤ Δ`, Tychonoff compactness without `[Fintype A]`, flow continuity, and Weierstrass
  attainment.
- `IsAlg1AuxOptimal`, `isAlg1AuxOptimal_iff_dinkelbach`, `IsAlg1Seq`, `alg1Iter`,
  `isAlg1Seq_iff_isDinkelbachSeq`, `isAlg1Seq_alg1Iter`: auxiliary LP and Dinkelbach equivalence.
- `inFlowUpperBound`, `alg1_stopping_iff`, `alg1_linear_convergence`: explicit denominator bound,
  `ρ = 0` stopping certificate, and global q-linear convergence with cluster-point optimality.

## Source correspondence

- `arXiv:2412.15776v2`, Section 3: the (MAF) epigraph program, Algorithm 1 (requiring initial
  feasibility `x₀ ∈ mafBoundedSet H' M Δ`, witnessed under entity self-sufficiency and `1 ≤ Δ` by
  `mafBoundedSet_nonempty`), and Theorem 5 (linear convergence under upper-bounded intensities).
-/

public section

open scoped ENNReal Finset

namespace Papers.arxiv_2412_15776

section OptimizationFormulation
variable {V A : Type*}

/-- Normalized nonnegative intensity feasible set for computing the MAF of `H'` over `M`:
coordinates outside `H'.arcs` vanish, active arc intensities are nonnegative, and every node in
`M` receives at least unit input flow (`1 ≤ H'.inFlow x v`). -/
def mafFeasibleSet (H' : MultiDirectedHypergraph V A) (M : Finset V) : Set (A → ℝ) :=
  {x : A → ℝ | (∀ a ∉ H'.arcs, x a = 0) ∧ (∀ a ∈ H'.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 1 ≤ H'.inFlow x v}
theorem mafFeasibleSet_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    mafFeasibleSet H' M = {x : A → ℝ | (∀ a ∉ H'.arcs, x a = 0) ∧
      (∀ a ∈ H'.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 1 ≤ H'.inFlow x v} := by rfl
@[simp, grind =] theorem mem_mafFeasibleSet_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} : x ∈ mafFeasibleSet H' M ↔ (∀ a ∉ H'.arcs, x a = 0) ∧
      (∀ a ∈ H'.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 1 ≤ H'.inFlow x v := by rfl

private lemma inFlow_pos_of_mem_mafFeasibleSet {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} (hx : x ∈ mafFeasibleSet H' M) {v : V} (hv : v ∈ M) : 0 < H'.inFlow x v :=
  lt_of_lt_of_le zero_lt_one (hx.2.2 v hv)

/-- Epigraph feasibility predicate `(x, α)` for the MAF mathematical program: `x` lies in
`mafFeasibleSet H' M`, `0 ≤ α`, and `α * H'.inFlow x v ≤ H'.outFlow x v` for all `v ∈ M`. -/
def IsMAFProgramFeasible (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ)
    (α : ℝ) : Prop :=
  x ∈ mafFeasibleSet H' M ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x v ≤ H'.outFlow x v
theorem isMAFProgramFeasible_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ)
    (α : ℝ) :
    IsMAFProgramFeasible H' M x α =
      (x ∈ mafFeasibleSet H' M ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x v ≤ H'.outFlow x v) := by rfl
@[simp, grind =] theorem isMAFProgramFeasible_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} {α : ℝ} : IsMAFProgramFeasible H' M x α ↔
      x ∈ mafFeasibleSet H' M ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x v ≤ H'.outFlow x v := by rfl

/-- Extended-real optimal value of the epigraph MAF program over `mafFeasibleSet H' M`. -/
noncomputable def mafProgramVal (H' : MultiDirectedHypergraph V A) (M : Finset V) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ x α, IsMAFProgramFeasible H' M x α ∧ r = ENNReal.ofReal α}
theorem mafProgramVal_def (H' : MultiDirectedHypergraph V A) (M : Finset V) : mafProgramVal H' M =
    sSup {r : ℝ≥0∞ | ∃ x α, IsMAFProgramFeasible H' M x α ∧ r = ENNReal.ofReal α} := by rfl

/-- Over nonempty `M`, `mafProgramVal H' M` equals the supremum of
`ENNReal.ofReal (ampFactorReal H' M x)` and of `ampFactor H' M x` over `mafFeasibleSet H' M`. -/
theorem mafProgramVal_eq_sSup_ampFactor {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) :
    mafProgramVal H' M =
        sSup ((fun x ↦ ENNReal.ofReal (ampFactorReal H' M x)) '' mafFeasibleSet H' M) ∧
      mafProgramVal H' M = sSup (ampFactor H' M '' mafFeasibleSet H' M) := by
  have hreal : mafProgramVal H' M =
      sSup ((fun x ↦ ENNReal.ofReal (ampFactorReal H' M x)) '' mafFeasibleSet H' M) := by
    rw [mafProgramVal_def]; apply le_antisymm
    · refine sSup_le ?_; rintro _ ⟨x, α, ⟨hx, _, hle⟩, rfl⟩
      have hα_le : α ≤ ampFactorReal H' M x := by
        rw [ampFactorReal_apply, Optimization.Fractional.le_genFracObj_iff_forall_mul_le
          (f := fun v y ↦ H'.outFlow y v) (g := fun v y ↦ H'.inFlow y v) hM
          (fun v hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx hv)]
        exact hle
      exact le_trans (ENNReal.ofReal_le_ofReal hα_le) (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
      have hnn := (ampFactor_eq_ofReal_ampFactorReal hM hx.2.1
        (fun v hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx hv)).1
      have hle : ∀ v ∈ M, ampFactorReal H' M x * H'.inFlow x v ≤ H'.outFlow x v := by
        rw [← Optimization.Fractional.le_genFracObj_iff_forall_mul_le
          (f := fun v y ↦ H'.outFlow y v) (g := fun v y ↦ H'.inFlow y v) hM
          (fun v hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx hv), ← ampFactorReal_apply]
      exact le_sSup ⟨x, ampFactorReal H' M x, ⟨hx, hnn, hle⟩, rfl⟩
  refine ⟨hreal, hreal.trans (congrArg sSup (Set.image_congr fun x hx ↦ ?_))⟩
  exact (ampFactor_eq_ofReal_ampFactorReal hM hx.2.1
    (fun v hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx hv)).2.symm

/-- Exact equivalence between `mafProgramVal H' M` and `maxAmpFactor H' M` whenever `M` is
nonempty and `H'` is entity self-sufficient on `M`. -/
theorem mafProgramVal_eq_maxAmpFactor {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) (hent : IsEntitySelfSufficient H' M) :
    mafProgramVal H' M = maxAmpFactor H' M := by
  classical
  apply le_antisymm
  · rw [mafProgramVal_def]; refine sSup_le ?_; rintro _ ⟨x, α, ⟨hx, _, hle⟩, rfl⟩
    rcases le_or_gt α 0 with hα0 | hα_pos
    · simp [ENNReal.ofReal_of_nonpos hα0]
    by_contra! hlt; set β := (maxAmpFactor H' M).toReal
    have hβ_eq : ENNReal.ofReal β = maxAmpFactor H' M := ENNReal.ofReal_toReal (ne_top_of_lt hlt)
    have hβ_lt : β < α := (ENNReal.ofReal_lt_ofReal_iff hα_pos).mp (hβ_eq ▸ hlt)
    set ε := (α - β) / 2 with hε_def
    have hε_pos : 0 < ε := by linarith [hε_def]
    have hαε_pos : 0 < α - ε := by linarith [hε_def, ENNReal.toReal_nonneg (a := maxAmpFactor H' M)]
    let u : A → ℝ := fun _ ↦ 1; set B : ℝ := max 1 (M.sup' hM (H'.inFlow u))
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set δ : ℝ := ε / ((α - ε) * B); let x' : A → ℝ := x + δ • u
    have hδ_pos : 0 < δ := div_pos hε_pos (mul_pos hαε_pos hB_pos)
    have hx'_pos : x' ∈ posIntensitySet H' := mem_posIntensitySet_iff.mpr fun a ha ↦ by
      simp only [x', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; linarith [hx.2.1 a ha]
    have hδ_eq : (α - ε) * δ * B = ε := by
      have hne1 : α - ε ≠ 0 := hαε_pos.ne'; have hne2 : B ≠ 0 := hB_pos.ne'
      simp only [δ]; field_simp
    have hx'_amp : α - ε ≤ ampFactorReal H' M x' := by
      rw [ampFactorReal_apply, Optimization.Fractional.le_genFracObj_iff_forall_mul_le
        (f := fun v y ↦ H'.outFlow y v) (g := fun v y ↦ H'.inFlow y v) hM
        (fun v hv ↦ hent.inFlow_pos hx'_pos hv)]
      intro v hv
      have hu_le : H'.inFlow u v ≤ B := (Finset.le_sup' (H'.inFlow u) hv).trans (le_max_right _ _)
      have h1 : ε ≤ ε * H'.inFlow x v := le_mul_of_one_le_right hε_pos.le (hx.2.2 v hv)
      have h2 : (α - ε) * δ * H'.inFlow u v ≤ ε :=
        (mul_le_mul_of_nonneg_left hu_le (mul_pos hαε_pos hδ_pos).le).trans_eq hδ_eq
      have h3 : 0 ≤ δ * H'.outFlow u v :=
        mul_nonneg hδ_pos.le (H'.outFlow_nonneg (fun _ _ ↦ zero_le_one) v)
      rw [H'.inFlow_add, H'.inFlow_smul, H'.outFlow_add, H'.outFlow_smul]; linarith [hle v hv]
    have hamp_le : ENNReal.ofReal (α - ε) ≤ maxAmpFactor H' M :=
      (ENNReal.ofReal_le_ofReal hx'_amp).trans
        ((hent.ampFactorReal_pos hM hx'_pos).2 ▸ le_maxAmpFactor hx'_pos)
    have hle_β := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (hβ_eq.symm ▸ hamp_le)
    linarith [hε_def]
  · rw [(mafProgramVal_eq_sSup_ampFactor hM).2, maxAmpFactor_def]; refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩; set mx : ℝ := M.inf' hM (H'.inFlow x)
    have hmx_pos : 0 < mx := (Finset.lt_inf'_iff hM).mpr fun v hv ↦ hent.inFlow_pos hx hv
    let x' : A → ℝ := fun a ↦ if a ∈ H'.arcs then (1 / mx) * x a else 0
    have hcongr : ∀ a ∈ H'.arcs, x' a = ((1 / mx) • x) a := fun a ha ↦ by simp [x', ha]
    have hx'_feas : x' ∈ mafFeasibleSet H' M :=
      ⟨fun a ha ↦ by simp [x', ha], fun a ha ↦ by
        simp only [x', ha, ↓reduceIte]
        exact mul_nonneg (one_div_nonneg.mpr hmx_pos.le) ((mem_posIntensitySet_iff.mp hx a ha).le),
      fun v hv ↦ by
        rw [H'.inFlow_congr hcongr, H'.inFlow_smul, one_div_mul_eq_div]
        exact (one_le_div hmx_pos).mpr (Finset.inf'_le (H'.inFlow x) hv)⟩
    have hamp : ampFactor H' M x = ampFactor H' M x' := by
      rw [ampFactor_congr hcongr, ampFactor_smul (one_div_pos.mpr hmx_pos)]
    exact hamp ▸ le_sSup ⟨x', hx'_feas, rfl⟩

private def unattainedWitness : MultiDirectedHypergraph (Fin 2) (Fin 2) where
  nodes := Finset.univ; arcs := Finset.univ
  src | 0 => {0} | 1 => {0, 1}
  tgt | 0 => {0, 0} | 1 => {1, 1}
  src_ne_zero a _ := by fin_cases a <;> simp
  tgt_ne_zero a _ := by fin_cases a <;> simp
  src_subset_nodes _ _ _ _ := Finset.mem_univ _
  tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tgt_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma unattainedWitness_mult :
    unattainedWitness.inMult 0 0 = 1 ∧ unattainedWitness.inMult 0 1 = 1 ∧
      unattainedWitness.inMult 1 0 = 0 ∧ unattainedWitness.inMult 1 1 = 1 ∧
      unattainedWitness.outMult 0 0 = 2 ∧ unattainedWitness.outMult 0 1 = 0 ∧
      unattainedWitness.outMult 1 0 = 0 ∧ unattainedWitness.outMult 1 1 = 2 := by
  have hin (v a : Fin 2) : unattainedWitness.inMult v a =
      @Multiset.count (Fin 2) inferInstance v (unattainedWitness.src a) := by
    rw [MultiDirectedHypergraph.inMult_def,
      Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
  have hout (v a : Fin 2) : unattainedWitness.outMult v a =
      @Multiset.count (Fin 2) inferInstance v (unattainedWitness.tgt a) := by
    rw [MultiDirectedHypergraph.outMult_def,
      Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
  simp only [hin, hout]; dsimp [unattainedWitness]; decide

private lemma unattainedWitness_flows (x : Fin 2 → ℝ) :
    unattainedWitness.inFlow x 0 = x 0 + x 1 ∧ unattainedWitness.inFlow x 1 = x 1 ∧
      unattainedWitness.outFlow x 0 = 2 * x 0 ∧ unattainedWitness.outFlow x 1 = 2 * x 1 := by
  have harcs : unattainedWitness.arcs = Finset.univ := rfl
  obtain ⟨hi00, hi01, hi10, hi11, ho00, ho01, ho10, ho11⟩ := unattainedWitness_mult
  exact ⟨by rw [MultiDirectedHypergraph.inFlow_def, harcs, Fin.sum_univ_two, hi00, hi01]; norm_num,
    by rw [MultiDirectedHypergraph.inFlow_def, harcs, Fin.sum_univ_two, hi10, hi11]; norm_num,
    by rw [MultiDirectedHypergraph.outFlow_def, harcs, Fin.sum_univ_two, ho00, ho01]; norm_num,
    by rw [MultiDirectedHypergraph.outFlow_def, harcs, Fin.sum_univ_two, ho10, ho11]; norm_num⟩

/-- Sharpness of upper boundedness: there exists a self-sufficient 2-node, 2-arc hypergraph
(`a₀ : 0 → 2·0`, `a₁ : 0 + 1 → 2·1`) whose MAF and mathematical program value both equal `2`,
yet no intensity vector in `mafFeasibleSet` attains `ampFactor = 2`. -/
theorem exists_selfSufficient_unattained_mafProgram :
    ∃ H' : MultiDirectedHypergraph (Fin 2) (Fin 2), IsSelfSufficient H' Finset.univ ∧
      maxAmpFactor H' Finset.univ = 2 ∧ mafProgramVal H' Finset.univ = 2 ∧
      ¬ ∃ x ∈ mafFeasibleSet H' Finset.univ, ampFactor H' Finset.univ x = 2 := by
  have harcs : unattainedWitness.arcs = Finset.univ := rfl
  obtain ⟨hi00, hi01, _, hi11, ho00, _, _, ho11⟩ := unattainedWitness_mult
  have hent : IsEntitySelfSufficient unattainedWitness Finset.univ :=
    isEntitySelfSufficient_iff.mpr fun v _ ↦ match v with
      | 0 => ⟨⟨0, by simp [harcs], by omega⟩, ⟨0, by simp [harcs], by omega⟩⟩
      | 1 => ⟨⟨1, by simp [harcs], by omega⟩, ⟨1, by simp [harcs], by omega⟩⟩
  have hss : IsSelfSufficient unattainedWitness Finset.univ :=
    isSelfSufficient_iff.mpr ⟨Finset.Subset.rfl, isArcSelfSufficient_iff.mpr fun a _ ↦ match a with
      | 0 => ⟨⟨0, Finset.mem_univ _, by omega⟩, ⟨0, Finset.mem_univ _, by omega⟩⟩
      | 1 => ⟨⟨1, Finset.mem_univ _, by omega⟩, ⟨0, Finset.mem_univ _, by omega⟩⟩, hent⟩
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hmax : maxAmpFactor unattainedWitness Finset.univ = 2 := by
    apply le_antisymm
    · rw [maxAmpFactor_def, h2]; refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 < x 0 := mem_posIntensitySet_iff.mp hx 0 (by simp [harcs])
      have hx1 : 0 < x 1 := mem_posIntensitySet_iff.mp hx 1 (by simp [harcs])
      have hf := unattainedWitness_flows x
      rw [ampFactor_apply]; refine (Finset.inf_le (Finset.mem_univ (0 : Fin 2))).trans ?_
      rw [nodeAmpRatio_apply, hf.1, hf.2.2.1, ← ENNReal.ofReal_div_of_pos (by linarith)]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr (by linarith))
    · by_contra! hlt; set β := (maxAmpFactor unattainedWitness Finset.univ).toReal
      have hβ_eq : ENNReal.ofReal β = maxAmpFactor unattainedWitness Finset.univ :=
        ENNReal.ofReal_toReal (ne_top_of_lt hlt)
      have hβ_lt : β < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (by rwa [hβ_eq, ← h2])
      set t : ℝ := max 1 ((2 + β) / (2 - β)); let xt : Fin 2 → ℝ := fun | 0 => t | 1 => 1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hxt_pos : xt ∈ posIntensitySet unattainedWitness :=
        mem_posIntensitySet_iff.mpr fun a _ ↦ match a with | 0 => ht_pos | 1 => zero_lt_one
      have hf := unattainedWitness_flows xt
      have hgt : β < ampFactorReal unattainedWitness Finset.univ xt := by
        rw [ampFactorReal_apply,
          Optimization.Fractional.lt_genFracObj_iff_forall_mem Finset.univ_nonempty]
        intro v _; match v with
        | 0 =>
          rw [hf.1, hf.2.2.1, show xt 0 = t from rfl, show xt 1 = 1 from rfl,
            lt_div_iff₀ (by linarith)]
          linarith [(div_le_iff₀ (by linarith : 0 < 2 - β)).mp (le_max_right 1 ((2 + β) / (2 - β)))]
        | 1 => rw [hf.2.1, hf.2.2.2, show xt 1 = 1 from rfl]; linarith
      have hle_max : ENNReal.ofReal (ampFactorReal unattainedWitness Finset.univ xt) ≤
          ENNReal.ofReal β := hβ_eq.symm ▸ (hent.ampFactorReal_pos Finset.univ_nonempty hxt_pos).2 ▸
            le_maxAmpFactor hxt_pos
      linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_max]
  refine ⟨unattainedWitness, hss, hmax,
    by rw [mafProgramVal_eq_maxAmpFactor Finset.univ_nonempty hent, hmax], ?_⟩
  rintro ⟨x, hx, hamp⟩; have hf := unattainedWitness_flows x
  have hx0 : 0 ≤ x 0 := hx.2.1 0 (by simp [harcs])
  have hx1 : 1 ≤ x 1 := by simpa only [hf.2.1] using hx.2.2 1 (Finset.mem_univ 1)
  have hle0 : ampFactor unattainedWitness Finset.univ x ≤ nodeAmpRatio unattainedWitness x 0 :=
    ampFactor_apply unattainedWitness Finset.univ x ▸ Finset.inf_le (Finset.mem_univ 0)
  rw [hamp, h2, nodeAmpRatio_apply, hf.1, hf.2.2.1,
    ← ENNReal.ofReal_div_of_pos (by linarith)] at hle0
  linarith [(le_div_iff₀ (by linarith : 0 < x 0 + x 1)).mp
    ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith) (by linarith))).mp hle0)]

end OptimizationFormulation

section BoundedRegionAndCompactness
variable {V A : Type*}

/-- Upper-bounded feasible intensity region: `x ∈ mafFeasibleSet H' M` with `x a ≤ Δ` on every
active hyperarc `a ∈ H'.arcs`. -/
def mafBoundedSet (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) : Set (A → ℝ) :=
  {x ∈ mafFeasibleSet H' M | ∀ a ∈ H'.arcs, x a ≤ Δ}
theorem mafBoundedSet_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) :
    mafBoundedSet H' M Δ = {x ∈ mafFeasibleSet H' M | ∀ a ∈ H'.arcs, x a ≤ Δ} := by rfl
@[simp, grind =] theorem mem_mafBoundedSet_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {Δ : ℝ} {x : A → ℝ} :
    x ∈ mafBoundedSet H' M Δ ↔ x ∈ mafFeasibleSet H' M ∧ ∀ a ∈ H'.arcs, x a ≤ Δ := by rfl

/-- Under entity self-sufficiency on `M` and `1 ≤ Δ`, `mafBoundedSet H' M Δ` is nonempty,
witnessed by the indicator vector of `H'.arcs`. -/
theorem mafBoundedSet_nonempty {H' : MultiDirectedHypergraph V A} {M : Finset V} {Δ : ℝ}
    (hent : IsEntitySelfSufficient H' M) (hΔ : 1 ≤ Δ) : (mafBoundedSet H' M Δ).Nonempty := by
  classical
  let x : A → ℝ := fun a ↦ if a ∈ H'.arcs then 1 else 0
  refine ⟨x, ⟨⟨fun a ha ↦ by simp [x, ha], fun a ha ↦ by simp [x, ha], fun v hv ↦ ?_⟩,
    fun a ha ↦ by simpa [x, ha] using hΔ⟩⟩
  rcases (isEntitySelfSufficient_iff.mp hent v hv).2 with ⟨a, ha, hmult⟩
  rw [H'.inFlow_def]
  have hm1 : (1 : ℝ) ≤ (H'.inMult v a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmult
  have hterm : (1 : ℝ) ≤ (H'.inMult v a : ℝ) * x a := by simpa [x, ha] using hm1
  exact hterm.trans (Finset.single_le_sum
    (fun b hb ↦ mul_nonneg (Nat.cast_nonneg _) (by simp [x, hb])) ha)

/-- Continuity of the input node-flow functional `x ↦ H'.inFlow x v` on `A → ℝ`. -/
theorem continuous_inFlow (H' : MultiDirectedHypergraph V A) (v : V) :
    Continuous (fun x : A → ℝ ↦ H'.inFlow x v) := by
  classical
  simp only [H'.inFlow_def]
  refine Finset.induction_on H'.arcs (by simpa using continuous_const) fun a s ha ih ↦ ?_
  rw [funext fun x ↦ Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih

/-- Continuity of the output node-flow functional `x ↦ H'.outFlow x v` on `A → ℝ`. -/
theorem continuous_outFlow (H' : MultiDirectedHypergraph V A) (v : V) :
    Continuous (fun x : A → ℝ ↦ H'.outFlow x v) := by
  simpa only [H'.inFlow_reverse] using continuous_inFlow H'.reverse v

/-- Compactness of `mafBoundedSet H' M Δ` in `A → ℝ` for arbitrary index types `V` and `A`. -/
theorem isCompact_mafBoundedSet (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) :
    IsCompact (mafBoundedSet H' M Δ) := by
  classical
  let box : Set (A → ℝ) := Set.pi Set.univ fun a ↦ if a ∈ H'.arcs then Set.Icc 0 Δ else {0}
  have hbox : IsCompact box := isCompact_univ_pi fun a ↦ by
    split_ifs <;> [exact isCompact_Icc; exact isCompact_singleton]
  have hclosed : IsClosed {x : A → ℝ | ∀ v ∈ M, 1 ≤ H'.inFlow x v} := by
    have heq : {x : A → ℝ | ∀ v ∈ M, 1 ≤ H'.inFlow x v} =
        ⋂ v : V, ⋂ (_ : v ∈ M), {x : A → ℝ | 1 ≤ H'.inFlow x v} := by ext x; simp
    exact heq ▸ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_inFlow H' v)
  have hset : mafBoundedSet H' M Δ = box ∩ {x : A → ℝ | ∀ v ∈ M, 1 ≤ H'.inFlow x v} := by
    ext x; simp only [mem_mafBoundedSet_iff, mem_mafFeasibleSet_iff, box, Set.mem_inter_iff,
      Set.mem_univ_pi, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hout, hnn, hin⟩, hle⟩ ↦ ⟨fun a ↦ ?_, hin⟩,
      fun ⟨hbox_mem, hin⟩ ↦ ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_, hin⟩, fun a ha ↦ ?_⟩⟩
    · split_ifs with ha <;> [exact ⟨hnn a ha, hle a ha⟩; exact hout a ha]
    · have h := hbox_mem a; simp only [ha, ↓reduceIte, Set.mem_singleton_iff] at h; exact h
    · have h := hbox_mem a; simp only [ha, ↓reduceIte, Set.mem_Icc] at h; exact h.1
    · have h := hbox_mem a; simp only [ha, ↓reduceIte, Set.mem_Icc] at h; exact h.2
  exact hset ▸ hbox.inter_right hclosed

/-- Real optimal amplification value over `mafBoundedSet H' M Δ`. -/
noncomputable def mafBoundedOptVal (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) : ℝ :=
  sSup (ampFactorReal H' M '' mafBoundedSet H' M Δ)
theorem mafBoundedOptVal_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) :
    mafBoundedOptVal H' M Δ = sSup (ampFactorReal H' M '' mafBoundedSet H' M Δ) := by rfl

/-- Weierstrass attainment of `mafBoundedOptVal H' M Δ` on nonempty `mafBoundedSet H' M Δ`. -/
theorem exists_isMaxOn_mafBoundedSet {H' : MultiDirectedHypergraph V A} {M : Finset V} {Δ : ℝ}
    (hM : M.Nonempty) (hne : (mafBoundedSet H' M Δ).Nonempty) :
    ∃ xStar ∈ mafBoundedSet H' M Δ, IsMaxOn (ampFactorReal H' M) (mafBoundedSet H' M Δ) xStar ∧
      ampFactorReal H' M xStar = mafBoundedOptVal H' M Δ := by
  rw [ampFactorReal_def, mafBoundedOptVal_def, ampFactorReal_def]
  obtain ⟨xStar, hxStar, hmax, heq⟩ :=
    Optimization.Fractional.exists_isMaxOn_genFracObj_of_isCompact
      (isCompact_mafBoundedSet H' M Δ) hne hM (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
      (fun v _ ↦ (continuous_inFlow H' v).continuousOn)
      (fun _ hx _ hv ↦ (inFlow_pos_of_mem_mafFeasibleSet hx.1 hv).ne')
  exact ⟨xStar, hxStar, hmax, heq.symm⟩

end BoundedRegionAndCompactness

section Algorithm1AndConvergence
variable {V A : Type*}

/-- Auxiliary LP optimality predicate on `mafBoundedSet H' M Δ` at parameter `α_it`. -/
def IsAlg1AuxOptimal (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ α_it ρ : ℝ)
    (xBar : A → ℝ) : Prop :=
  0 ≤ ρ ∧ xBar ∈ mafBoundedSet H' M Δ ∧
    (∀ v ∈ M, ρ ≤ H'.outFlow xBar v - α_it * H'.inFlow xBar v) ∧
    ∀ (ρ' : ℝ) (y : A → ℝ), 0 ≤ ρ' → y ∈ mafBoundedSet H' M Δ →
      (∀ v ∈ M, ρ' ≤ H'.outFlow y v - α_it * H'.inFlow y v) → ρ' ≤ ρ
theorem isAlg1AuxOptimal_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ α_it ρ : ℝ)
    (xBar : A → ℝ) : IsAlg1AuxOptimal H' M Δ α_it ρ xBar = (0 ≤ ρ ∧ xBar ∈ mafBoundedSet H' M Δ ∧
      (∀ v ∈ M, ρ ≤ H'.outFlow xBar v - α_it * H'.inFlow xBar v) ∧
      ∀ (ρ' : ℝ) (y : A → ℝ), 0 ≤ ρ' → y ∈ mafBoundedSet H' M Δ →
        (∀ v ∈ M, ρ' ≤ H'.outFlow y v - α_it * H'.inFlow y v) → ρ' ≤ ρ) := by rfl
@[simp, grind =] theorem isAlg1AuxOptimal_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {Δ α_it ρ : ℝ} {xBar : A → ℝ} : IsAlg1AuxOptimal H' M Δ α_it ρ xBar ↔
      0 ≤ ρ ∧ xBar ∈ mafBoundedSet H' M Δ ∧
        (∀ v ∈ M, ρ ≤ H'.outFlow xBar v - α_it * H'.inFlow xBar v) ∧
        ∀ (ρ' : ℝ) (y : A → ℝ), 0 ≤ ρ' → y ∈ mafBoundedSet H' M Δ →
          (∀ v ∈ M, ρ' ≤ H'.outFlow y v - α_it * H'.inFlow y v) → ρ' ≤ ρ := by rfl

/-- At `x_it ∈ mafBoundedSet H' M Δ` with `α_it = ampFactorReal H' M x_it`, `(ρ, xBar)` solves
the auxiliary LP iff `xBar` maximizes `dinkelbachResidual` and `ρ = dinkelbachVal`. -/
theorem isAlg1AuxOptimal_iff_dinkelbach {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) {Δ α_it ρ : ℝ} {x_it xBar : A → ℝ}
    (hx_it : x_it ∈ mafBoundedSet H' M Δ) (hα : α_it = ampFactorReal H' M x_it) :
    IsAlg1AuxOptimal H' M Δ α_it ρ xBar ↔ xBar ∈ mafBoundedSet H' M Δ ∧
      IsMaxOn (Optimization.Fractional.dinkelbachResidual M (fun v y ↦ H'.outFlow y v)
        (fun v y ↦ H'.inFlow y v) α_it) (mafBoundedSet H' M Δ) xBar ∧
      ρ = Optimization.Fractional.dinkelbachVal (mafBoundedSet H' M Δ) M
        (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) α_it := by
  let f : V → (A → ℝ) → ℝ := fun v y ↦ H'.outFlow y v
  let g : V → (A → ℝ) → ℝ := fun v y ↦ H'.inFlow y v
  have hr_zero : Optimization.Fractional.dinkelbachResidual M f g α_it x_it = 0 :=
    hα ▸ ampFactorReal_apply H' M x_it ▸ Optimization.Fractional.dinkelbachResidual_genFracObj hM
      (fun v hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx_it.1 hv)
  constructor
  · rintro ⟨hρ_nn, hxBar, hfeas, hopt⟩
    have hρ_le : ρ ≤ Optimization.Fractional.dinkelbachResidual M f g α_it xBar :=
      (Optimization.Fractional.le_dinkelbachResidual_iff_forall_mem hM).mpr hfeas
    have hall_le_ρ : ∀ y ∈ mafBoundedSet H' M Δ,
        Optimization.Fractional.dinkelbachResidual M f g α_it y ≤ ρ := fun y hy ↦ by
      rcases lt_or_ge (Optimization.Fractional.dinkelbachResidual M f g α_it y) 0 with hneg | hnn
      · linarith
      · exact hopt _ y hnn hy
          ((Optimization.Fractional.le_dinkelbachResidual_iff_forall_mem hM).mp le_rfl)
    have hρ_eq_res := le_antisymm hρ_le (hall_le_ρ xBar hxBar)
    have hmax : IsMaxOn (Optimization.Fractional.dinkelbachResidual M f g α_it)
        (mafBoundedSet H' M Δ) xBar :=
      isMaxOn_iff.mpr fun y hy ↦ (hall_le_ρ y hy).trans_eq hρ_eq_res
    exact ⟨hxBar, hmax, hρ_eq_res.trans
      (Optimization.Fractional.dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn hxBar hmax)⟩
  · rintro ⟨hxBar, hmax, hρ_eq⟩
    have hres_eq :=
      (Optimization.Fractional.dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn hxBar hmax).trans
        hρ_eq.symm
    refine ⟨by linarith [isMaxOn_iff.mp hmax x_it hx_it], hxBar,
      (Optimization.Fractional.le_dinkelbachResidual_iff_forall_mem hM).mp hres_eq.symm.le,
      fun _ y _ hy hfeas' ↦ ((Optimization.Fractional.le_dinkelbachResidual_iff_forall_mem hM).mpr
        hfeas').trans ((isMaxOn_iff.mp hmax y hy).trans_eq hres_eq)⟩

/-- Iterate sequence predicate for the parametric LP MAF algorithm on `mafBoundedSet H' M Δ`. -/
def IsAlg1Seq (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) (xSeq : ℕ → A → ℝ) : Prop :=
  xSeq 0 ∈ mafBoundedSet H' M Δ ∧
    ∀ k, ∃ ρ, IsAlg1AuxOptimal H' M Δ (ampFactorReal H' M (xSeq k)) ρ (xSeq (k + 1))
theorem isAlg1Seq_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) (xSeq : ℕ → A → ℝ) :
    IsAlg1Seq H' M Δ xSeq = (xSeq 0 ∈ mafBoundedSet H' M Δ ∧
      ∀ k, ∃ ρ, IsAlg1AuxOptimal H' M Δ (ampFactorReal H' M (xSeq k)) ρ (xSeq (k + 1))) := by rfl
@[simp, grind =] theorem isAlg1Seq_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} {Δ : ℝ}
    {xSeq : ℕ → A → ℝ} : IsAlg1Seq H' M Δ xSeq ↔ xSeq 0 ∈ mafBoundedSet H' M Δ ∧
      ∀ k, ∃ ρ, IsAlg1AuxOptimal H' M Δ (ampFactorReal H' M (xSeq k)) ρ (xSeq (k + 1)) := by rfl

/-- Every iterate of an `IsAlg1Seq` remains in `mafBoundedSet H' M Δ`. -/
theorem IsAlg1Seq.mem {H' : MultiDirectedHypergraph V A} {M : Finset V} {Δ : ℝ}
    {xSeq : ℕ → A → ℝ} (hseq : IsAlg1Seq H' M Δ xSeq) : ∀ k, xSeq k ∈ mafBoundedSet H' M Δ
  | 0 => hseq.1
  | k + 1 => (hseq.2 k).choose_spec.2.1

/-- Equivalence between `IsAlg1Seq` and `Optimization.Fractional.IsDinkelbachSeq` on
`mafBoundedSet`. -/
theorem isAlg1Seq_iff_isDinkelbachSeq {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) {Δ : ℝ} {xSeq : ℕ → A → ℝ} :
    IsAlg1Seq H' M Δ xSeq ↔ Optimization.Fractional.IsDinkelbachSeq (mafBoundedSet H' M Δ) M
      (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) xSeq := by
  refine ⟨fun hseq ↦ Optimization.Fractional.isDinkelbachSeq_iff.mpr ⟨hseq.mem, fun k ↦ ?_⟩,
    fun hdink ↦ ⟨hdink.mem 0, fun k ↦ ?_⟩⟩
  · simpa only [ampFactorReal_apply] using
      ((isAlg1AuxOptimal_iff_dinkelbach hM (hseq.mem k) rfl).mp (hseq.2 k).choose_spec).2.1
  · refine ⟨Optimization.Fractional.dinkelbachVal (mafBoundedSet H' M Δ) M
      (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) (ampFactorReal H' M (xSeq k)), ?_⟩
    rw [isAlg1AuxOptimal_iff_dinkelbach hM (hdink.mem k) rfl]
    exact ⟨hdink.mem (k + 1), by simpa only [ampFactorReal_apply] using hdink.isMaxOn_succ k, rfl⟩

/-- Constructive iterate sequence starting from `x₀ ∈ mafBoundedSet H' M Δ`, instantiating
`Optimization.Fractional.dinkelbachIter` and freezing `x_{k+1} = x_k` once `ρ = 0`. -/
noncomputable def alg1Iter (H' : MultiDirectedHypergraph V A) {M : Finset V} (hM : M.Nonempty)
    (Δ : ℝ) (x₀ : A → ℝ) (hx₀ : x₀ ∈ mafBoundedSet H' M Δ) : ℕ → A → ℝ :=
  Optimization.Fractional.dinkelbachIter
    (isCompact_mafBoundedSet H' M Δ) (Set.nonempty_of_mem hx₀) hM
    (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
    (fun v _ ↦ (continuous_inFlow H' v).continuousOn) x₀
theorem alg1Iter_def (H' : MultiDirectedHypergraph V A) {M : Finset V} (hM : M.Nonempty)
    (Δ : ℝ) (x₀ : A → ℝ) (hx₀ : x₀ ∈ mafBoundedSet H' M Δ) :
    alg1Iter H' hM Δ x₀ hx₀ =
      Optimization.Fractional.dinkelbachIter (isCompact_mafBoundedSet H' M Δ)
        (Set.nonempty_of_mem hx₀) hM (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
        (fun v _ ↦ (continuous_inFlow H' v).continuousOn) x₀ := by rfl
@[simp, grind =] theorem alg1Iter_zero (H' : MultiDirectedHypergraph V A) {M : Finset V}
    (hM : M.Nonempty) (Δ : ℝ) (x₀ : A → ℝ) (hx₀ : x₀ ∈ mafBoundedSet H' M Δ) :
    alg1Iter H' hM Δ x₀ hx₀ 0 = x₀ := by
  rw [alg1Iter_def]
  exact Optimization.Fractional.dinkelbachIter_zero (isCompact_mafBoundedSet H' M Δ)
    (Set.nonempty_of_mem hx₀) hM (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
    (fun v _ ↦ (continuous_inFlow H' v).continuousOn) x₀

/-- The constructive iterate sequence `alg1Iter` satisfies `IsAlg1Seq H' M Δ`. -/
theorem isAlg1Seq_alg1Iter (H' : MultiDirectedHypergraph V A) {M : Finset V} (hM : M.Nonempty)
    (Δ : ℝ) (x₀ : A → ℝ) (hx₀ : x₀ ∈ mafBoundedSet H' M Δ) :
    IsAlg1Seq H' M Δ (alg1Iter H' hM Δ x₀ hx₀) := by
  rw [isAlg1Seq_iff_isDinkelbachSeq hM, alg1Iter_def]
  exact Optimization.Fractional.isDinkelbachSeq_dinkelbachIter (isCompact_mafBoundedSet H' M Δ)
    (Set.nonempty_of_mem hx₀) hM (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
    (fun v _ ↦ (continuous_inFlow H' v).continuousOn)
    (fun _ hx _ hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx.1 hv) hx₀

/-- Explicit uniform upper bound on `H'.inFlow x v` over `x ∈ mafBoundedSet H' M Δ`, `v ∈ M`. -/
noncomputable def inFlowUpperBound (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) : ℝ :=
  max 1 (Δ * ((M.sup fun v ↦ ∑ a ∈ H'.arcs, H'.inMult v a : ℕ) : ℝ))
theorem inFlowUpperBound_def (H' : MultiDirectedHypergraph V A) (M : Finset V) (Δ : ℝ) :
    inFlowUpperBound H' M Δ =
      max 1 (Δ * ((M.sup fun v ↦ ∑ a ∈ H'.arcs, H'.inMult v a : ℕ) : ℝ)) := by rfl

/-- Uniform two-sided denominator bounds `1 ≤ H'.inFlow x v ≤ inFlowUpperBound H' M Δ`. -/
theorem inFlow_bounds_of_mem_mafBoundedSet {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {Δ : ℝ} {x : A → ℝ} (hx : x ∈ mafBoundedSet H' M Δ) {v : V} (hv : v ∈ M) :
    1 ≤ H'.inFlow x v ∧ H'.inFlow x v ≤ inFlowUpperBound H' M Δ := by
  refine ⟨hx.1.2.2 v hv, ?_⟩
  have harcs_ne : H'.arcs.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    linarith [hx.1.2.2 v hv, show H'.inFlow x v = 0 by simp [H'.inFlow_def, hemp]]
  obtain ⟨a₀, ha₀⟩ := harcs_ne
  have hΔ_nn : 0 ≤ Δ := le_trans (hx.1.2.1 a₀ ha₀) (hx.2 a₀ ha₀)
  have hsum_le : H'.inFlow x v ≤ Δ * ((∑ a ∈ H'.arcs, H'.inMult v a : ℕ) : ℝ) := by
    rw [H'.inFlow_def, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha ↦ by
      linarith [mul_le_mul_of_nonneg_left (hx.2 a ha) (Nat.cast_nonneg (H'.inMult v a))]
  have hsup_le := Nat.cast_le (α := ℝ).mpr
    (Finset.le_sup (f := fun w ↦ ∑ a ∈ H'.arcs, H'.inMult w a) hv)
  rw [inFlowUpperBound_def]
  exact (hsum_le.trans (mul_le_mul_of_nonneg_left hsup_le hΔ_nn)).trans (le_max_right _ _)

private lemma bddAbove_genFracObj_mafBoundedSet {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {Δ : ℝ} (hM : M.Nonempty) (hne : (mafBoundedSet H' M Δ).Nonempty) :
    BddAbove (Optimization.Fractional.genFracObj M (fun v y ↦ H'.outFlow y v)
      (fun v y ↦ H'.inFlow y v) '' mafBoundedSet H' M Δ) := by
  obtain ⟨_, _, hmax, _⟩ := exists_isMaxOn_mafBoundedSet hM hne
  simpa only [← ampFactorReal_def] using hmax.bddAbove

/-- Exact `ρ = 0` termination certificate for the auxiliary LP at `x_it ∈ mafBoundedSet H' M Δ`. -/
theorem alg1_stopping_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} (hM : M.Nonempty)
    {Δ ρ : ℝ} {x_it xBar : A → ℝ} (hx_it : x_it ∈ mafBoundedSet H' M Δ)
    (hopt : IsAlg1AuxOptimal H' M Δ (ampFactorReal H' M x_it) ρ xBar) :
    (ρ = 0 ↔ ampFactorReal H' M x_it = mafBoundedOptVal H' M Δ) ∧
      (ρ = 0 ↔ IsMaxOn (ampFactorReal H' M) (mafBoundedSet H' M Δ) x_it) := by
  obtain ⟨_, _, hρ_eq⟩ := (isAlg1AuxOptimal_iff_dinkelbach hM hx_it rfl).mp hopt
  have hbdd := bddAbove_genFracObj_mafBoundedSet hM ⟨x_it, hx_it⟩
  have hgm : ∀ x ∈ mafBoundedSet H' M Δ, ∀ v ∈ M, 1 ≤ H'.inFlow x v :=
    fun _ hx _ hv ↦ (inFlow_bounds_of_mem_mafBoundedSet hx hv).1
  have hgM : ∀ x ∈ mafBoundedSet H' M Δ, ∀ v ∈ M, H'.inFlow x v ≤ inFlowUpperBound H' M Δ :=
    fun _ hx _ hv ↦ (inFlow_bounds_of_mem_mafBoundedSet hx hv).2
  have hroot := Optimization.Fractional.dinkelbachVal_eq_zero_iff
    ⟨x_it, hx_it⟩ hM zero_lt_one hgm hgM hbdd (lam := ampFactorReal H' M x_it)
  have hcert := Optimization.Fractional.isMaxOn_genFracObj_iff_dinkelbachVal_eq_zero hM zero_lt_one
    hgm hgM hbdd (x := x_it)
  rw [hρ_eq]
  refine ⟨by simpa only [← ampFactorReal_def, ← mafBoundedOptVal_def] using hroot, ?_⟩
  simp only [← ampFactorReal_def, hx_it, true_and] at hcert; exact hcert.symm

/-- Global q-linear convergence of the parametric LP MAF algorithm on `mafBoundedSet H' M Δ`:
along any `IsAlg1Seq H' M Δ xSeq` on nonempty `M`, `ampFactorReal` is monotone nondecreasing,
contracts geometrically at rate `1 - 1 / inFlowUpperBound H' M Δ`, converges to
`mafBoundedOptVal H' M Δ`, and admits a globally optimal cluster point in `mafBoundedSet`. -/
theorem alg1_linear_convergence {H' : MultiDirectedHypergraph V A} {M : Finset V} (hM : M.Nonempty)
    {Δ : ℝ} {xSeq : ℕ → A → ℝ} (hseq : IsAlg1Seq H' M Δ xSeq) :
    Monotone (fun k ↦ ampFactorReal H' M (xSeq k)) ∧
      (∀ k, 0 ≤ mafBoundedOptVal H' M Δ - ampFactorReal H' M (xSeq k) ∧
        mafBoundedOptVal H' M Δ - ampFactorReal H' M (xSeq k) ≤
          (1 - 1 / inFlowUpperBound H' M Δ) ^ k *
            (mafBoundedOptVal H' M Δ - ampFactorReal H' M (xSeq 0))) ∧
      Filter.Tendsto (fun k ↦ ampFactorReal H' M (xSeq k)) Filter.atTop
        (nhds (mafBoundedOptVal H' M Δ)) ∧
      ∃ xStar ∈ mafBoundedSet H' M Δ, MapClusterPt xStar Filter.atTop xSeq ∧
        IsMaxOn (ampFactorReal H' M) (mafBoundedSet H' M Δ) xStar ∧
        ampFactorReal H' M xStar = mafBoundedOptVal H' M Δ := by
  have hdink := (isAlg1Seq_iff_isDinkelbachSeq hM).mp hseq
  have hbdd := bddAbove_genFracObj_mafBoundedSet hM ⟨xSeq 0, hseq.1⟩
  have hgm : ∀ x ∈ mafBoundedSet H' M Δ, ∀ v ∈ M, 1 ≤ H'.inFlow x v :=
    fun _ hx _ hv ↦ (inFlow_bounds_of_mem_mafBoundedSet hx hv).1
  have hgM : ∀ x ∈ mafBoundedSet H' M Δ, ∀ v ∈ M, H'.inFlow x v ≤ inFlowUpperBound H' M Δ :=
    fun _ hx _ hv ↦ (inFlow_bounds_of_mem_mafBoundedSet hx hv).2
  have hgpos : ∀ x ∈ mafBoundedSet H' M Δ, ∀ v ∈ M, 0 < H'.inFlow x v :=
    fun _ hx _ hv ↦ inFlow_pos_of_mem_mafFeasibleSet hx.1 hv
  refine ⟨by
      simpa only [← ampFactorReal_def] using
        Optimization.Fractional.monotone_genFracObj_of_isDinkelbachSeq hM hgpos hdink,
    fun k ↦ by
      simpa only [← ampFactorReal_def, ← mafBoundedOptVal_def] using
        Optimization.Fractional.sub_genFracObj_le_pow_mul_of_isDinkelbachSeq
          hM zero_lt_one hgm hgM hbdd hdink k,
    by
      simpa only [← ampFactorReal_def, ← mafBoundedOptVal_def] using
        Optimization.Fractional.tendsto_genFracObj_of_isDinkelbachSeq
          hM zero_lt_one hgm hgM hbdd hdink,
    by
      simpa only [← ampFactorReal_def, ← mafBoundedOptVal_def] using
        Optimization.Fractional.exists_mapClusterPt_isMaxOn_of_isDinkelbachSeq
          (isCompact_mafBoundedSet H' M Δ) hM (fun v _ ↦ (continuous_outFlow H' v).continuousOn)
          (fun v _ ↦ (continuous_inFlow H' v).continuousOn) hgpos hdink⟩

end Algorithm1AndConvergence

end Papers.arxiv_2412_15776
