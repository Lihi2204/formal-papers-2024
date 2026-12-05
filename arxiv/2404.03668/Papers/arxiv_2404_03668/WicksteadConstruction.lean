module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Khabaoui, K. El Fahri, J. H'michane, "A
   Note on the Ideals E^a Which Are Discrete", arXiv:2404.03668,
   https://arxiv.org/abs/2404.03668v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_03668/README.md.
-/

public import Papers.arxiv_2404_03668.Defs
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Meyer-Nieberg Disjoint Sequences, Wickstead's Construction, and $c_0$-Factorization Operators

Counterexample constructions for Theorems 1.1 and 1.2 of H. Khabaoui, K. El Fahri, and
J. H'michane, *"A note on the ideals $E^a$ which are discrete"* (`arXiv:2404.03668v1`).
-/

public section

open BanachLattice Bornology Filter Function Metric NormedSpace OrderedDual PaperLib
  PaperLib.NormedSpace PaperLib.OrderedDual Set Topology
open scoped ENNReal NNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2404_03668

section DisjointSequence
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- **Meyer-Nieberg Theorem 2.4.2**: if `¬ HasOrderContinuousNorm F`, there exist `0 ≤ y : F` and
pairwise disjoint `ySeq : ℕ → F` in `Set.Icc 0 y` with `‖ySeq n‖ = 1` for all `n`. -/
theorem exists_disjoint_norm_one_le_of_not_hasOrderContinuousNorm [CompleteSpace F]
    (hnot : ¬ HasOrderContinuousNorm F) :
    ∃ (y : F) (ySeq : ℕ → F), 0 ≤ y ∧ (∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y) ∧
      (∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) ∧ (∀ n, ‖ySeq n‖ = 1) := by
  rw [hasOrderContinuousNorm_iff_forall_disjoint_bddAbove] at hnot; push Not at hnot
  obtain ⟨d, hdisj, ⟨u, hdu⟩, hnot_lim⟩ := hnot
  rw [Metric.tendsto_nhds] at hnot_lim; push Not at hnot_lim
  obtain ⟨ε, hε, hfreq⟩ := hnot_lim; rw [Filter.frequently_atTop] at hfreq
  have hstep (N : ℕ) : ∃ k > N, ε ≤ ‖d k‖ := by
    obtain ⟨k, hk, hdist⟩ := hfreq (N + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist; exact ⟨k, by omega, hdist⟩
  choose nxt hnxt_gt hnxt_norm using hstep
  let pre : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
  let φ (n : ℕ) : ℕ := nxt (pre n)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnxt_gt (φ n)
  have hφ_norm (n : ℕ) : ε ≤ ‖d (φ n)‖ := hnxt_norm (pre n)
  have hφ_pos (n : ℕ) : 0 < ‖d (φ n)‖ := hε.trans_le (hφ_norm n)
  have hu0 : 0 ≤ u := (hdu 0).1.trans (hdu 0).2
  refine ⟨ε⁻¹ • u, fun n ↦ ‖d (φ n)‖⁻¹ • d (φ n), smul_nonneg (inv_nonneg.mpr hε.le) hu0,
    fun n ↦ ⟨smul_nonneg (inv_nonneg.mpr (hφ_pos n).le) (hdu (φ n)).1,
      (smul_le_smul_of_nonneg_left (hdu (φ n)).2 (inv_nonneg.mpr (hφ_pos n).le)).trans
        (smul_le_smul_of_nonneg_right (inv_anti₀ hε (hφ_norm n)) hu0)⟩,
    fun m n hmn ↦ VectorLattice.disjoint_smul_left _
      (VectorLattice.disjoint_smul_right _ (hdisj _ _ (hφ_strict.injective.ne hmn))),
    fun n ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hφ_pos n).le),
      inv_mul_cancel₀ (hφ_pos n).ne']⟩

/-- Finite sums of a pairwise disjoint sequence in `[0, y]` remain in `[0, y]`. -/
theorem sum_le_of_pairwise_disjoint_nonneg {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {y : G} {ySeq : ℕ → G} (hy0 : 0 ≤ y)
    (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) (s : Finset ℕ) :
    0 ≤ ∑ k ∈ s, ySeq k ∧ (∀ m ∉ s, VectorLattice.Disjoint (∑ k ∈ s, ySeq k) (ySeq m)) ∧
      ∑ k ∈ s, ySeq k ≤ y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun m _ ↦ by simp, hy0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup := VectorLattice.add_eq_sup_of_disjoint_of_nonneg (hySeq a).1 ih.1 (ih.2.1 a ha).symm
    refine ⟨add_nonneg (hySeq a).1 ih.1, fun m hm ↦ ?_, hsup ▸ sup_le (hySeq a).2 ih.2.2⟩
    rw [Finset.mem_insert, not_or] at hm
    exact VectorLattice.disjoint_add_left (hdisj a m (Ne.symm hm.1)) (ih.2.1 m hm.2)

omit [HasSolidNorm F] in
/-- For pairwise disjoint `ySeq n ≥ 0`, `|∑ k ∈ s, α k • ySeq k| = ∑ k ∈ s, |α k| • ySeq k`. -/
theorem abs_sum_smul_eq_sum_abs_smul_of_pairwise_disjoint {ySeq : ℕ → F} (hySeq0 : ∀ n, 0 ≤ ySeq n)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) (α : ℕ → ℝ) (s : Finset ℕ) :
    |∑ k ∈ s, α k • ySeq k| = ∑ k ∈ s, |α k| • ySeq k := by
  classical
  suffices haux : (∀ m ∉ s, VectorLattice.Disjoint (∑ k ∈ s, α k • ySeq k) (ySeq m)) ∧
      |∑ k ∈ s, α k • ySeq k| = ∑ k ∈ s, |α k| • ySeq k from haux.2
  induction s using Finset.induction_on with
  | empty => exact ⟨fun m _ ↦ by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hda := VectorLattice.disjoint_smul_left (α a) (ih.1 a ha).symm
    refine ⟨fun m hm ↦ ?_, by rw [VectorLattice.abs_add_eq_of_disjoint hda, ih.2,
      VectorLattice.abs_smul, abs_of_nonneg (hySeq0 a)]⟩
    rw [Finset.mem_insert, not_or] at hm
    exact VectorLattice.disjoint_add_left
      (VectorLattice.disjoint_smul_left (α a) (hdisj a m (Ne.symm hm.1))) (ih.1 m hm.2)
end DisjointSequence

section WicksteadConstruction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma apply_mono {g : OrderedDual E} (hg : 0 ≤ g) {u v : E} (huv : u ≤ v) :
    ofOrderedDual g u ≤ ofOrderedDual g v := by
  have := nonneg_iff.mp hg _ (sub_nonneg.mpr huv); rw [map_sub] at this; linarith

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma bddAbove_range_inf_nsmul {g : OrderedDual E} (hg : 0 ≤ g) (w a : E) :
    BddAbove (range fun n : ℕ ↦ ofOrderedDual g (w ⊓ n • a)) :=
  ⟨ofOrderedDual g w, by rintro _ ⟨n, rfl⟩; exact apply_mono hg inf_le_left⟩

private lemma truncProj_apply_eq_zero_of_inf_eq_zero {a w : E} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hdisj : w ⊓ a = 0) (h : OrderedDual E) (hh : 0 ≤ h) :
    ofOrderedDual (truncProj a ha h hh) w = 0 := by
  rw [truncProj_apply_of_nonneg a ha h hh hw]; simp [inf_nsmul_eq_zero hw ha hdisj]

private lemma truncProj_add_of_inf_eq_zero {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdisj : a ⊓ b = 0) (h : OrderedDual E) (hh : 0 ≤ h) :
    truncProj (a + b) (add_nonneg ha hb) h hh = truncProj a ha h hh + truncProj b hb h hh := by
  suffices hpos : ∀ ⦃z : E⦄, 0 ≤ z → ofOrderedDual (truncProj (a + b) (add_nonneg ha hb) h hh) z =
        ofOrderedDual (truncProj a ha h hh) z + ofOrderedDual (truncProj b hb h hh) z by
    ext z; rw [map_add, add_apply, ← posPart_sub_negPart z, map_sub, map_sub, map_sub,
      hpos (posPart_nonneg z), hpos (negPart_nonneg z)]; ring
  intro z hz
  rw [truncProj_apply_of_nonneg (a + b) (add_nonneg ha hb) h hh hz,
    truncProj_apply_of_nonneg a ha h hh hz, truncProj_apply_of_nonneg b hb h hh hz]
  have hmono {u : E} (hu : 0 ≤ u) : Monotone (fun n : ℕ ↦ ofOrderedDual h (z ⊓ n • u)) :=
    fun _ _ hmn ↦ apply_mono hh (inf_le_inf_left z (nsmul_le_nsmul_left hu hmn))
  have hinf_eq (n : ℕ) : z ⊓ n • (a + b) = (z ⊓ n • a) + (z ⊓ n • b) := by
    refine le_antisymm ?_ ?_
    · rw [nsmul_add]; exact inf_add_le_add_inf hz (nsmul_nonneg ha n) (nsmul_nonneg hb n)
    · have hnab := inf_nsmul_eq_zero (nsmul_nonneg ha n) hb
        (inf_comm b (n • a) ▸ inf_nsmul_eq_zero hb ha (inf_comm a b ▸ hdisj) n) n
      have hinf0 : (z ⊓ n • a) ⊓ (z ⊓ n • b) = 0 :=
        le_antisymm ((inf_le_inf inf_le_right inf_le_right).trans_eq hnab)
          (le_inf (le_inf hz (nsmul_nonneg ha n)) (le_inf hz (nsmul_nonneg hb n)))
      rw [← inf_add_sup (z ⊓ n • a) (z ⊓ n • b), hinf0, zero_add, nsmul_add]
      exact sup_le (inf_le_inf_left z (le_add_of_nonneg_right (nsmul_nonneg hb n)))
        (inf_le_inf_left z (le_add_of_nonneg_left (nsmul_nonneg ha n)))
  have hL := tendsto_atTop_ciSup (hmono (add_nonneg ha hb)) (bddAbove_range_inf_nsmul hh z (a + b))
  have hR := (tendsto_atTop_ciSup (hmono ha) (bddAbove_range_inf_nsmul hh z a)).add
    (tendsto_atTop_ciSup (hmono hb) (bddAbove_range_inf_nsmul hh z b))
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ by rw [hinf_eq n, map_add])

section ExactHalving
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
  [IsOrderedAddMonoid G] [PosSMulMono ℝ G] [HasSolidNorm G] [HasOrderContinuousNorm G]

private lemma isComponent_principalBandProj_aux {a v : G} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    IsComponent v (principalBandProj ha v) := by
  let P := principalBandProj ha; let c : G := P v
  have hc0 : 0 ≤ c := principalBandProj_nonneg ha hv; have hcv : c ≤ v := principalBandProj_le ha hv
  have hPc : P c = c := by
    simpa [P, c] using DFunLike.congr_fun (principalBandProj_comp_of_le ha ha le_rfl) v
  let d : G := c ⊓ (v - c); have hd0 : 0 ≤ d := le_inf hc0 (sub_nonneg.mpr hcv)
  have hd_le_Pd : d ≤ P d := by
    have h1 := principalBandProj_le ha (sub_nonneg.mpr (inf_le_left : d ≤ c))
    rw [show P d = c - P (c - d) by rw [map_sub, hPc, sub_sub_cancel]]
    exact (sub_sub_cancel c d).symm.le.trans (sub_le_sub_left h1 c)
  have hPd_le_zero : P d ≤ 0 := by
    have h1 := principalBandProj_nonneg ha (sub_nonneg.mpr (inf_le_right : d ≤ v - c))
    rw [map_sub, map_sub, hPc, sub_self, zero_sub, neg_nonneg] at h1; exact h1
  exact ⟨hc0, hcv, le_antisymm (hd_le_Pd.trans hPd_le_zero) hd0⟩

private lemma exists_component_le_half_of_not_isAtom {e w : G} (hw_pos : 0 < w) (hwe : w ≤ e)
    (hno_atom : ¬ VectorLattice.IsAtom w) (f : StrongDual ℝ G) (hf0 : ∀ ⦃x : G⦄, 0 ≤ x → 0 ≤ f x)
    (hf_strict : ∀ ⦃z : G⦄, 0 ≤ z → z ≤ e → f z = 0 → z = 0) :
    ∃ c : G, IsComponent w c ∧ 0 < f c ∧ f c ≤ f w / 2 := by
  rw [VectorLattice.isAtom_iff] at hno_atom; push Not at hno_atom
  obtain ⟨a, b, ha0, haw, hb0, hbw, hab_disj, ha_ne, hb_ne⟩ := hno_atom hw_pos.ne'
  rw [abs_of_nonneg hw_pos.le] at haw hbw
  let c₁ : G := principalBandProj ha0 w
  have hc₁ : IsComponent w c₁ := isComponent_principalBandProj_aux ha0 hw_pos.le
  have ha_le : a ≤ c₁ := by
    have h2 := principalBandProj_nonneg ha0 (sub_nonneg.mpr haw)
    rw [map_sub, principalBandProj_self ha0, sub_nonneg] at h2; exact h2
  have hb_le : b ≤ w - c₁ := by
    have hPb := principalBandProj_eq_zero_of_inf_eq_zero ha0 hb0
      (inf_comm a b ▸ (VectorLattice.disjoint_iff_of_nonneg ha0 hb0).mp hab_disj)
    refine le_sub_comm.mp ?_
    calc c₁ = principalBandProj ha0 b + principalBandProj ha0 (w - b) := by
          dsimp [c₁]; rw [← map_add, add_sub_cancel]
      _ ≤ w - b := by rw [hPb, zero_add]; exact principalBandProj_le ha0 (sub_nonneg.mpr hbw)
  have hfc₁ : 0 < f c₁ := lt_of_le_of_ne (hf0 hc₁.1) fun h0 ↦ not_lt_of_ge
    ((hf_strict hc₁.1 (hc₁.2.1.trans hwe) h0.symm) ▸ ha_le) (lt_of_le_of_ne ha0 ha_ne.symm)
  have hf_compl : 0 < f (w - c₁) := lt_of_le_of_ne (hf0 (sub_nonneg.mpr hc₁.2.1)) fun h0 ↦
    not_lt_of_ge ((hf_strict (sub_nonneg.mpr hc₁.2.1) ((sub_le_self w hc₁.1).trans hwe) h0.symm) ▸
      hb_le) (lt_of_le_of_ne hb0 hb_ne.symm)
  have hsum : f c₁ + f (w - c₁) = f w := by rw [← map_add, add_sub_cancel]
  rcases le_total (f c₁) (f (w - c₁)) with hle | hle
  · exact ⟨c₁, hc₁, hfc₁, by linarith⟩
  · exact ⟨w - c₁, hc₁.sub_self_comp hw_pos.le, hf_compl, by linarith⟩

private lemma exists_component_apply_eq_half {e : G}
    (hno_atom : ∀ u : G, 0 < u → u ≤ e → ¬ VectorLattice.IsAtom u)
    (f : StrongDual ℝ G) (hf0 : ∀ ⦃x : G⦄, 0 ≤ x → 0 ≤ f x)
    (hf_strict : ∀ ⦃z : G⦄, 0 ≤ z → z ≤ e → f z = 0 → z = 0)
    {v : G} (hv0 : 0 ≤ v) (hve : v ≤ e) :
    ∃ c : G, IsComponent v c ∧ f c = f v / 2 := by
  let t : ℝ := f v / 2; have ht0 : 0 ≤ t := div_nonneg (hf0 hv0) (by norm_num)
  let SubState := {c : G // IsComponent v c ∧ f c ≤ t}
  let S_set (c : G) : Set ℝ := {r : ℝ | ∃ d : G, IsComponent (v - c) d ∧ f d ≤ t - f c ∧ r = f d}
  have hS_zero (s : SubState) : 0 ∈ S_set s.1 := ⟨0, isComponent_zero (sub_nonneg.mpr s.2.1.2.1),
    by simp [sub_nonneg.mpr s.2.2], (map_zero f).symm⟩
  have hS_bdd (s : SubState) : BddAbove (S_set s.1) :=
    ⟨t - f s.1, by rintro _ ⟨d, _, hd_le, rfl⟩; exact hd_le⟩
  have hstep (s : SubState) : ∃ d : G, IsComponent (v - s.1) d ∧
      f d ≤ t - f s.1 ∧ sSup (S_set s.1) / 2 ≤ f d := by
    rcases (le_csSup (hS_bdd s) (hS_zero s)).eq_or_lt with h0 | hpos
    · exact ⟨0, isComponent_zero (sub_nonneg.mpr s.2.1.2.1),
        by simp [sub_nonneg.mpr s.2.2], by simp [← h0]⟩
    · obtain ⟨_, ⟨d, hd_comp, hd_le, rfl⟩, hd_gt⟩ :=
        exists_lt_of_lt_csSup ⟨0, hS_zero s⟩ (half_lt_self hpos)
      exact ⟨d, hd_comp, hd_le, hd_gt.le⟩
  let seq : ℕ → SubState := Nat.rec ⟨0, isComponent_zero hv0, by simpa using ht0⟩ fun _ prev ↦
    let d := Classical.choose (hstep prev); have hd := Classical.choose_spec (hstep prev)
    have hdisj : prev.1 ⊓ d = 0 := le_antisymm
      ((inf_le_inf_left prev.1 hd.1.2.1).trans_eq prev.2.1.2.2) (le_inf prev.2.1.1 hd.1.1)
    have hadd : prev.1 + d = prev.1 ⊔ d := by rw [← inf_add_sup prev.1 d, hdisj, zero_add]
    ⟨prev.1 + d, hadd.symm ▸ prev.2.1.sup_comp ((prev.2.1.sub_self_comp hv0).trans hd.1),
      by rw [map_add]; linarith [hd.2.1]⟩
  have hseq_mono : Monotone (fun n ↦ (seq n).1) := monotone_nat_of_le_succ fun n ↦
    le_add_of_nonneg_right (Classical.choose_spec (hstep (seq n))).1.1
  have hseq_step (n : ℕ) : sSup (S_set (seq n).1) / 2 ≤ f (seq (n + 1)).1 - f (seq n).1 := by
    change sSup (S_set (seq n).1) / 2 ≤
      f ((seq n).1 + Classical.choose (hstep (seq n))) - f (seq n).1
    rw [map_add, add_sub_cancel_left]; exact (Classical.choose_spec (hstep (seq n))).2.2
  obtain ⟨c₀, hc₀_lim⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hseq_mono
    ⟨v, by rintro _ ⟨n, rfl⟩; exact (seq n).2.1.2.1⟩
  have hc₀_lub := isLUB_of_tendsto_atTop hseq_mono hc₀_lim
  have hc₀0 : 0 ≤ c₀ := ge_of_tendsto' hc₀_lim fun n ↦ (seq n).2.1.1
  have hc₀v : c₀ ≤ v := le_of_tendsto' hc₀_lim fun n ↦ (seq n).2.1.2.1
  have hc₀_comp : IsComponent v c₀ := by
    refine ⟨hc₀0, hc₀v, le_antisymm ?_ (le_inf hc₀0 (sub_nonneg.mpr hc₀v))⟩
    have hdiff_lim : Tendsto (fun n ↦ ‖c₀ - (seq n).1‖) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := c₀)).sub hc₀_lim; rw [sub_self] at h1
      exact tendsto_zero_iff_norm_tendsto_zero.mp h1
    refine (norm_le_zero_iff.mp (ge_of_tendsto' hdiff_lim fun n ↦ ?_)).le
    have hn_le : (seq n).1 ≤ c₀ := hc₀_lub.1 ⟨n, rfl⟩
    have h1 : c₀ ⊓ (v - c₀) ≤ ((seq n).1 + (c₀ - (seq n).1)) ⊓ (v - (seq n).1) :=
      inf_le_inf (add_sub_cancel (seq n).1 c₀).symm.le (sub_le_sub_left hn_le v)
    have h2 := add_inf_le_add_inf (seq n).2.1.1 (sub_nonneg.mpr hn_le)
      (sub_nonneg.mpr (seq n).2.1.2.1)
    rw [(seq n).2.1.2.2, zero_add] at h2
    exact norm_le_norm_of_nonneg_of_le (le_inf hc₀0 (sub_nonneg.mpr hc₀v))
      ((h1.trans h2).trans inf_le_left)
  have hfc₀_lim : Tendsto (fun n ↦ f (seq n).1) atTop (𝓝 (f c₀)) :=
    (f.continuous.tendsto c₀).comp hc₀_lim
  refine ⟨c₀, hc₀_comp, le_antisymm (le_of_tendsto' hfc₀_lim fun n ↦ (seq n).2.2) ?_⟩
  by_contra hlt; push Not at hlt
  have hvc₀_pos : 0 < v - c₀ := lt_of_le_of_ne (sub_nonneg.mpr hc₀v) fun h0 ↦ by
    have : f v - f c₀ = 0 := by rw [← map_sub, ← h0, map_zero]
    linarith [hf0 hv0]
  have hvc₀_e : v - c₀ ≤ e := (sub_le_self v hc₀0).trans hve
  have hiter (k : ℕ) :
      ∃ c : G, IsComponent (v - c₀) c ∧ 0 < f c ∧ f c ≤ (1 / 2 : ℝ) ^ k * f (v - c₀) := by
    induction k with
    | zero => exact ⟨v - c₀, isComponent_self hvc₀_pos.le, lt_of_le_of_ne (hf0 hvc₀_pos.le) fun h0 ↦
        hvc₀_pos.ne' (hf_strict hvc₀_pos.le hvc₀_e h0.symm), by simp⟩
    | succ k ih =>
      obtain ⟨c', hc', hfc', hle'⟩ := ih
      have hc'_pos : 0 < c' := lt_of_le_of_ne hc'.1 fun h0 ↦ hfc'.ne (by simp [← h0])
      obtain ⟨c, hc, hfc, hle⟩ :=
        exists_component_le_half_of_not_isAtom hc'_pos (hc'.2.1.trans hvc₀_e)
          (hno_atom c' hc'_pos (hc'.2.1.trans hvc₀_e)) f hf0 hf_strict
      exact ⟨c, hc'.trans hc, hfc, by rw [pow_succ', mul_assoc]; linarith⟩
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * f (v - c₀)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (f (v - c₀))
  obtain ⟨k, hk⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (t - f c₀) (sub_pos.mpr hlt))
  obtain ⟨d, hd_comp, hfd_pos, hfd_le⟩ := hiter k
  have hfd_bound (n : ℕ) : f d ≤ 2 * (f (seq (n + 1)).1 - f (seq n).1) := by
    have hn_le : (seq n).1 ≤ c₀ := hc₀_lub.1 ⟨n, rfl⟩
    have hfn_le : f (seq n).1 ≤ f c₀ := by
      have := hf0 (sub_nonneg.mpr hn_le); rw [map_sub] at this; linarith
    have hd_mem : f d ∈ S_set (seq n).1 :=
      ⟨d, ((hc₀_comp.sub_self_comp hv0).comp_of_le (sub_le_self v (seq n).2.1.1)
        (sub_le_sub_left hn_le v)).trans hd_comp,
        (hfd_le.trans (hk k le_rfl).le).trans (sub_le_sub_left hfn_le t), rfl⟩
    linarith [le_csSup (hS_bdd (seq n)) hd_mem, hseq_step n]
  have hdiff0 : Tendsto (fun n ↦ 2 * (f (seq (n + 1)).1 - f (seq n).1)) atTop (𝓝 0) := by
    simpa [sub_self] using ((hfc₀_lim.comp (tendsto_add_atTop_nat 1)).sub hfc₀_lim).const_mul 2
  linarith [ge_of_tendsto' hdiff0 hfd_bound]
end ExactHalving

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), F k = ∑ j ∈ Finset.range m, (F (2 * j) + F (2 * j + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-- **Wickstead's Construction on Non-Discrete $E^a$**: if `¬ VectorLattice.IsAtomic E^a`, there
exist an L-weakly compact weakly null sequence `x : ℕ → E`, `0 ≤ h : OrderedDual E`,
`g ∈ Set.Icc (-h) h`, `gSeq : ℕ → OrderedDual E` in `Set.Icc (-h) h` converging weak* to `g`,
and `ε > 0` such that `ε < ofOrderedDual (gSeq n) (x n)` for all `n`. -/
theorem exists_lwc_weakNull_and_weakStar_of_not_isAtomic_orderContinuousPart [CompleteSpace E]
    (hnot : ¬ VectorLattice.IsAtomic (orderContinuousPart E)) :
    ∃ (x : ℕ → E) (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E) (ε : ℝ),
      IsLwcSet (Set.range x) ∧ Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) ∧
      0 ≤ h ∧ g ∈ Set.Icc (-h) h ∧ (∀ n, gSeq n ∈ Set.Icc (-h) h) ∧
      (∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop (𝓝 (ofOrderedDual g z))) ∧
      0 < ε ∧ (∀ n, ε < ofOrderedDual (gSeq n) (x n)) := by
  let Ea := orderContinuousPart E
  rw [VectorLattice.isAtomic_iff] at hnot; push Not at hnot
  obtain ⟨x₀, hx₀_pos, hno_atom_x₀⟩ := hnot
  have hx₀_ne : (x₀ : E) ≠ 0 := Subtype.ext_iff.not.mp hx₀_pos.ne'
  obtain ⟨f₀, _, hf₀_eval⟩ := exists_dual_vector ℝ (x₀ : E) (norm_ne_zero_iff.mpr hx₀_ne)
  let h₀ : OrderedDual E := |toOrderedDual f₀|; have hh₀ : 0 ≤ h₀ := abs_nonneg _
  have hh₀_x₀ : 0 < ofOrderedDual h₀ x₀.1 := by
    have h2 := abs_apply_le_abs_apply (toOrderedDual f₀) x₀.1
    rw [abs_of_nonneg (show (0 : E) ≤ x₀.1 from hx₀_pos.le)] at h2
    have h3 : ofOrderedDual (toOrderedDual f₀) x₀.1 = ‖x₀.1‖ := by
      change f₀ x₀.1 = ‖x₀.1‖; exact hf₀_eval
    rw [h3] at h2
    exact ((norm_pos_iff.mpr hx₀_ne).trans_le (le_abs_self _)).trans_le h2
  let fEa : StrongDual ℝ Ea := (ofOrderedDual h₀).comp Ea.subtypeL
  have hfEa0 : ∀ ⦃w : Ea⦄, 0 ≤ w → 0 ≤ fEa w := fun w hw ↦ hh₀ w.1 hw
  obtain ⟨e, he_comp, hfEa_compl, hfEa_strict⟩ := exists_carrier_component hx₀_pos.le fEa hfEa0
  have hfEa_e_pos : 0 < fEa e := by
    have h1 : fEa x₀ - fEa e = 0 := by rw [← map_sub, hfEa_compl]
    rw [← sub_eq_zero.mp h1]
    exact hh₀_x₀
  have he0 : 0 ≤ e := he_comp.1; have he1_0 : 0 ≤ e.1 := he0
  have hno_atom_e (u : Ea) (hu_pos : 0 < u) (hue : u ≤ e) : ¬ VectorLattice.IsAtom u :=
    hno_atom_x₀ u hu_pos (hue.trans he_comp.2.1)
  let h : OrderedDual E := truncProj e.1 he1_0 h₀ hh₀
  have hh : 0 ≤ h := truncProj_nonneg e.1 he1_0 h₀ hh₀
  let halfComp (v : Ea) : Ea := by
    classical
    exact if hv : 0 ≤ v ∧ v ≤ e then
      Classical.choose (exists_component_apply_eq_half hno_atom_e fEa hfEa0 hfEa_strict hv.1 hv.2)
    else 0
  have hhalf_spec {v : Ea} (hv0 : 0 ≤ v) (hve : v ≤ e) :
      IsComponent v (halfComp v) ∧ fEa (halfComp v) = fEa v / 2 := by
    dsimp [halfComp]; split_ifs with hv
    · exact Classical.choose_spec
        (exists_component_apply_eq_half hno_atom_e fEa hfEa0 hfEa_strict hv0 hve)
    · exact (hv ⟨hv0, hve⟩).elim
  let tree : ℕ → ℕ → Ea := Nat.rec (fun k ↦ if k = 0 then e else 0) fun _ prev k ↦
    if k % 2 = 0 then halfComp (prev (k / 2)) else prev (k / 2) - halfComp (prev (k / 2))
  have htree_comp (n : ℕ) : ∀ k, IsComponent e (tree n k) := by
    induction n with
    | zero =>
      intro k; dsimp [tree]; split_ifs <;> [exact isComponent_self he0; exact isComponent_zero he0]
    | succ n ih =>
      intro k; have hp := ih (k / 2); have hh_p := (hhalf_spec hp.1 hp.2.1).1
      dsimp [tree]; split_ifs <;> [exact hp.trans hh_p; exact hp.trans (hh_p.sub_self_comp hp.1)]
  have htree1_0 (n k : ℕ) : 0 ≤ (tree n k).1 := (htree_comp n k).1
  have htree_even (n j : ℕ) : tree (n + 1) (2 * j) = halfComp (tree n j) := by
    change (if (2 * j) % 2 = 0 then halfComp (tree n ((2 * j) / 2)) else _) = _
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  have htree_odd (n j : ℕ) : tree (n + 1) (2 * j + 1) = tree n j - halfComp (tree n j) := by
    change (if (2 * j + 1) % 2 = 0 then _ else
      tree n ((2 * j + 1) / 2) - halfComp (tree n ((2 * j + 1) / 2))) = _
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [hdiv]
  have htree_add (n j : ℕ) : tree (n + 1) (2 * j) + tree (n + 1) (2 * j + 1) = tree n j := by
    rw [htree_even, htree_odd, add_sub_cancel]
  have htree_pair_disj (n j : ℕ) : tree (n + 1) (2 * j) ⊓ tree (n + 1) (2 * j + 1) = 0 := by
    rw [htree_even, htree_odd]; exact (hhalf_spec (htree_comp n j).1 (htree_comp n j).2.1).1.2.2
  have htree_disj (n : ℕ) : ∀ j k, j ≠ k → tree n j ⊓ tree n k = 0 := by
    induction n with
    | zero =>
      intro j k hjk; dsimp [tree]; split_ifs with hj hk hk
      · exact (hjk (hj.trans hk.symm)).elim
      · exact inf_eq_right.mpr he0
      · exact inf_eq_left.mpr he0
      · exact inf_idem 0
    | succ n ih =>
      intro j k hjk
      have hle_p (m : ℕ) : tree (n + 1) m ≤ tree n (m / 2) := by
        have hp := htree_comp n (m / 2); have hh_p := (hhalf_spec hp.1 hp.2.1).1
        change (if m % 2 = 0 then halfComp (tree n (m / 2)) else _) ≤ _
        split_ifs <;> [exact hh_p.2.1; exact sub_le_self _ hh_p.1]
      by_cases hdiv : j / 2 = k / 2
      · rcases (show (j = 2 * (j / 2) ∧ k = 2 * (j / 2) + 1) ∨
            (j = 2 * (j / 2) + 1 ∧ k = 2 * (j / 2)) by omega) with ⟨hj_eq, hk_eq⟩ | ⟨hj_eq, hk_eq⟩
        · rw [hj_eq, hk_eq]; exact htree_pair_disj n (j / 2)
        · rw [hj_eq, hk_eq, inf_comm]; exact htree_pair_disj n (j / 2)
      · exact le_antisymm ((inf_le_inf (hle_p j) (hle_p k)).trans_eq (ih _ _ hdiv))
          (le_inf (htree_comp (n + 1) j).1 (htree_comp (n + 1) k).1)
  have hfEa_tree (n : ℕ) : ∀ k < 2 ^ n, fEa (tree n k) = (1 / 2 : ℝ) ^ n * fEa e := by
    induction n with
    | zero => intro k hk; have hk0 : k = 0 := by omega
              subst hk0; simp [tree]
    | succ n ih =>
      intro k hk; have hk_div : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hh_p := hhalf_spec (htree_comp n (k / 2)).1 (htree_comp n (k / 2)).2.1
      change fEa (if k % 2 = 0 then halfComp (tree n (k / 2)) else _) = _
      split_ifs
      · rw [hh_p.2, ih _ hk_div, pow_succ']; ring
      · rw [map_sub, hh_p.2, ih _ hk_div, pow_succ']; ring
  let P (n k : ℕ) : OrderedDual E := truncProj (tree n k).1 (htree1_0 n k) h₀ hh₀
  have hP0 (n k : ℕ) : 0 ≤ P n k := truncProj_nonneg (tree n k).1 (htree1_0 n k) h₀ hh₀
  have hP_add (n j : ℕ) : P (n + 1) (2 * j) + P (n + 1) (2 * j + 1) = P n j := by
    dsimp [P]
    rw [← truncProj_add_of_inf_eq_zero (htree1_0 (n + 1) (2 * j)) (htree1_0 (n + 1) (2 * j + 1))
      (congrArg Subtype.val (htree_pair_disj n j)) h₀ hh₀]
    congr 1; exact congrArg Subtype.val (htree_add n j)
  have hP_sum (n : ℕ) : ∑ k ∈ Finset.range (2 ^ n), P n k = h := by
    induction n with
    | zero => simp [P, h, tree]
    | succ n ih => rw [pow_succ', sum_range_two_mul]; simpa only [hP_add] using ih
  have hpow_le (k : ℕ) : (-1 : ℝ) ≤ (-1 : ℝ) ^ k ∧ (-1 : ℝ) ^ k ≤ 1 :=
    abs_le.mp (by rw [abs_pow, abs_neg, abs_one, one_pow])
  let r (n : ℕ) : Ea := ∑ k ∈ Finset.range (2 ^ n), (-1 : ℝ) ^ k • tree n k
  have hr_val (n : ℕ) : (r n).1 = ∑ j ∈ Finset.range (2 ^ n), (-1 : ℝ) ^ j • (tree n j).1 := by
    dsimp [r]; push_cast; rfl
  have hr_Icc (n : ℕ) : r n ∈ Set.Icc (-e) e := by
    have htree_sum : ∑ k ∈ Finset.range (2 ^ n), tree n k = e := by
      induction n with
      | zero => simp [tree]
      | succ n ih => rw [pow_succ', sum_range_two_mul]; simpa only [htree_add] using ih
    refine ⟨?_, ?_⟩
    · rw [← htree_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa using smul_le_smul_of_nonneg_right (hpow_le k).1 (htree_comp n k).1
    · rw [← htree_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa using smul_le_smul_of_nonneg_right (hpow_le k).2 (htree_comp n k).1
  let ψ (n : ℕ) : OrderedDual E := ∑ k ∈ Finset.range (2 ^ n), (-1 : ℝ) ^ k • P n k
  have hψ_Icc (n : ℕ) : ψ n ∈ Set.Icc (-h) h := by
    refine ⟨?_, ?_⟩
    · rw [← hP_sum n, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa using smul_le_smul_of_nonneg_right (hpow_le k).1 (hP0 n k)
    · rw [← hP_sum n]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa using smul_le_smul_of_nonneg_right (hpow_le k).2 (hP0 n k)
  have hP_eval_tree (n j k : ℕ) (hj : j < 2 ^ n) :
      ofOrderedDual (P n k) (tree n j).1 = if k = j then (1 / 2 : ℝ) ^ n * fEa e else 0 := by
    split_ifs with hkj
    · subst hkj; dsimp [P]
      rw [truncProj_self _ (htree1_0 n k) h₀ hh₀]; exact hfEa_tree n k hj
    · exact truncProj_apply_eq_zero_of_inf_eq_zero (htree1_0 n k) (htree1_0 n j)
        (congrArg Subtype.val (htree_disj n j k (Ne.symm hkj))) h₀ hh₀
  have hψ_eval_tree (n j : ℕ) (hj : j < 2 ^ n) :
      ofOrderedDual (ψ n) (tree n j).1 = (-1 : ℝ) ^ j * ((1 / 2 : ℝ) ^ n * fEa e) := by
    dsimp [ψ]; rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [map_smul, smul_apply, smul_eq_mul, hP_eval_tree n j _ hj, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (2 ^ n)) j]; simp [Finset.mem_range.mpr hj]
  have hψ_eval_self (n : ℕ) : ofOrderedDual (ψ n) (r n).1 = fEa e := by
    rw [hr_val n, map_sum]
    have hterm : ∀ j ∈ Finset.range (2 ^ n),
        ofOrderedDual (ψ n) ((-1 : ℝ) ^ j • (tree n j).1) = (1 / 2 : ℝ) ^ n * fEa e := fun j hj ↦ by
      rw [map_smul, smul_eq_mul, hψ_eval_tree n j (Finset.mem_range.mp hj), ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_two, ← mul_assoc, ← mul_pow]; norm_num
  have htree_val_add (m j : ℕ) :
      (tree m j).1 = (tree (m + 1) (2 * j)).1 + (tree (m + 1) (2 * j + 1)).1 :=
    congrArg Subtype.val (htree_add m j).symm
  have hψ_eval_add (d : ℕ) : ∀ m, ∀ j < 2 ^ m, ofOrderedDual (ψ (m + 1 + d)) (tree m j).1 = 0 := by
    induction d with
    | zero =>
      intro m j hj
      rw [Nat.add_zero, htree_val_add m j, map_add,
        hψ_eval_tree (m + 1) (2 * j) (by rw [pow_succ']; omega),
        hψ_eval_tree (m + 1) (2 * j + 1) (by rw [pow_succ']; omega), pow_succ (-1 : ℝ) (2 * j)]
      ring
    | succ d ih =>
      intro m j hj; have heq : m + 1 + (d + 1) = (m + 1) + 1 + d := by omega
      rw [htree_val_add m j, map_add, heq, ih (m + 1) (2 * j) (by rw [pow_succ']; omega),
        ih (m + 1) (2 * j + 1) (by rw [pow_succ']; omega), add_zero]
  have hψ_eval_r_lt {m n : ℕ} (hmn : m < n) : ofOrderedDual (ψ n) (r m).1 = 0 := by
    rw [hr_val m, map_sum, show n = m + 1 + (n - (m + 1)) by omega]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_smul, smul_eq_mul, hψ_eval_add (n - (m + 1)) m j (Finset.mem_range.mp hj), mul_zero]
  have hψ_wstar_Icc {z : E} (hz0 : 0 ≤ z) (hze : z ≤ e.1) :
      Tendsto (fun n ↦ ofOrderedDual (ψ n) z) atTop (𝓝 0) := by
    let μ (n k : ℕ) : ℝ := ofOrderedDual (P n k) z
    have hμ_le (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) : μ n k ≤ (1 / 2 : ℝ) ^ n * fEa e := by
      dsimp [μ, P]
      rw [truncProj_apply_of_nonneg (tree n k).1 (htree1_0 n k) h₀ hh₀ hz0, ← hfEa_tree n k hk]
      refine csSup_le (range_nonempty _) ?_; rintro _ ⟨m, rfl⟩; refine apply_mono hh₀ ?_
      have htree_le : (tree n k).1 ≤ e.1 := (htree_comp n k).2.1
      have hcomp_val : (tree n k).1 ⊓ (e.1 - (tree n k).1) = 0 :=
        congrArg Subtype.val (htree_comp n k).2.2
      have hdisj_m := inf_nsmul_eq_zero (sub_nonneg.mpr htree_le) (htree1_0 n k)
        (inf_comm (tree n k).1 (e.1 - (tree n k).1) ▸ hcomp_val) m
      calc z ⊓ m • (tree n k).1
          ≤ ((tree n k).1 + (e.1 - (tree n k).1)) ⊓ m • (tree n k).1 := by
            rw [add_sub_cancel]; exact inf_le_inf_right _ hze
        _ ≤ (tree n k).1 ⊓ m • (tree n k).1 + (e.1 - (tree n k).1) ⊓ m • (tree n k).1 :=
            add_inf_le_add_inf (htree1_0 n k) (sub_nonneg.mpr htree_le)
              (nsmul_nonneg (htree1_0 n k) m)
        _ ≤ (tree n k).1 := by rw [hdisj_m, add_zero]; exact inf_le_left
    have hμ_add (n j : ℕ) : μ (n + 1) (2 * j) + μ (n + 1) (2 * j + 1) = μ n j := by
      dsimp [μ]; rw [← add_apply, ← map_add, hP_add]
    have hμ_sum (n : ℕ) : ∑ k ∈ Finset.range (2 ^ n), μ n k = ofOrderedDual h z := by
      dsimp [μ]; rw [← Finset.sum_apply, ← FunLike.coe_sum, ← map_sum, hP_sum]
    let S (n : ℕ) : ℝ := (2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n), (μ n k) ^ 2
    have hS_diff (n : ℕ) : S (n + 1) - S n = (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ n),
          (μ (n + 1) (2 * j) - μ (n + 1) (2 * j + 1)) ^ 2 := by
      dsimp [S]; rw [pow_succ' (2 : ℝ) n, pow_succ' 2 n, sum_range_two_mul]
      have h1 : (2 * (2 : ℝ) ^ n) *
          ∑ j ∈ Finset.range (2 ^ n), (μ (n + 1) (2 * j) ^ 2 + μ (n + 1) (2 * j + 1) ^ 2) =
          (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ n),
            2 * (μ (n + 1) (2 * j) ^ 2 + μ (n + 1) (2 * j + 1) ^ 2) := by
        rw [← Finset.mul_sum]; ring
      rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hμ_add n j]; ring
    have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
      have : 0 ≤ S (n + 1) - S n := by
        rw [hS_diff n]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hS_bdd (n : ℕ) : S n ≤ (fEa e) ^ 2 := by
      have h1 : ∑ k ∈ Finset.range (2 ^ n), (μ n k) ^ 2 ≤
          ((1 / 2 : ℝ) ^ n * fEa e) * ∑ k ∈ Finset.range (2 ^ n), μ n k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hμ_le n (Finset.mem_range.mp hk)) (hP0 n k z hz0)
      calc S n ≤ (2 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n * fEa e) * ∑ k ∈ Finset.range (2 ^ n), μ n k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = fEa e * ofOrderedDual h z := by
            rw [hμ_sum n, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (fEa e) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_left
              ((apply_mono hh hze).trans_eq (truncProj_self e.1 he1_0 h₀ hh₀)) hfEa_e_pos.le
    have hψ_sq (n : ℕ) : (ofOrderedDual (ψ (n + 1)) z) ^ 2 ≤ S (n + 1) - S n := by
      have hval : ofOrderedDual (ψ (n + 1)) z =
          ∑ j ∈ Finset.range (2 ^ n), (μ (n + 1) (2 * j) - μ (n + 1) (2 * j + 1)) := by
        dsimp [ψ, μ]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply, pow_succ' 2 n, sum_range_two_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_smul, smul_apply, smul_eq_mul, pow_add, pow_mul, neg_one_sq, one_pow,
          one_mul, pow_one]; ring
      rw [hval, hS_diff n]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ n)) (fun _ ↦ (1 : ℝ))
        (fun j ↦ μ (n + 1) (2 * j) - μ (n + 1) (2 * j + 1))
    have hS_lim := tendsto_atTop_ciSup hS_mono ⟨(fEa e) ^ 2, by rintro _ ⟨n, rfl⟩; exact hS_bdd n⟩
    have hdiff_lim : Tendsto (fun n ↦ S (n + 1) - S n) atTop (𝓝 0) := by
      simpa [sub_self] using (hS_lim.comp (tendsto_add_atTop_nat 1)).sub hS_lim
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (S (n + 1) - S n)) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_lim; rwa [Real.sqrt_zero] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun n ↦ by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hψ_sq n)) hsqrt_lim))
  have hψ_wstar (z : E) : Tendsto (fun n ↦ ofOrderedDual (ψ n) z) atTop (𝓝 0) := by
    revert z
    suffices hpos : ∀ ⦃z : E⦄, 0 ≤ z → Tendsto (fun n ↦ ofOrderedDual (ψ n) z) atTop (𝓝 0) by
      intro z; have h1 := (hpos (posPart_nonneg z)).sub (hpos (negPart_nonneg z))
      rw [sub_zero] at h1; exact h1.congr fun n ↦ by rw [← map_sub, posPart_sub_negPart]
    intro z hz0; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨M₀, rfl⟩, hM₀⟩ := exists_lt_of_lt_csSup (range_nonempty _)
      (show ofOrderedDual h z - ε / 2 < sSup (range fun M : ℕ ↦ ofOrderedDual h₀ (z ⊓ M • e.1)) by
        rw [← truncProj_apply_of_nonneg e.1 he1_0 h₀ hh₀ hz0]; linarith [half_pos hε])
    let M : ℕ := max M₀ 1; have hM_pos : 0 < (M : ℝ) := by positivity
    let zM : E := z ⊓ M • e.1; have hzM0 : 0 ≤ zM := le_inf hz0 (nsmul_nonneg he1_0 M)
    have hzM_le : (M : ℝ)⁻¹ • zM ≤ e.1 := by
      have h1 : zM ≤ (M : ℝ) • e.1 := by rw [Nat.cast_smul_eq_nsmul]; exact inf_le_right
      simpa [inv_smul_smul₀ hM_pos.ne'] using
        smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
    have hzM_lim : Tendsto (fun n ↦ ofOrderedDual (ψ n) zM) atTop (𝓝 0) := by
      have h1 := (hψ_wstar_Icc (smul_nonneg (inv_nonneg.mpr hM_pos.le) hzM0) hzM_le).const_mul
        (M : ℝ)
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by rw [← smul_eq_mul, ← map_smul, smul_inv_smul₀ hM_pos.ne']
    have hhzM : ofOrderedDual h₀ (z ⊓ M₀ • e.1) ≤ ofOrderedDual h zM := by
      rw [truncProj_apply_of_nonneg e.1 he1_0 h₀ hh₀ hzM0]
      have hle : z ⊓ M₀ • e.1 ≤ zM ⊓ M • e.1 := by
        dsimp [zM]; rw [inf_assoc, inf_idem]
        exact inf_le_inf_left z (nsmul_le_nsmul_left he1_0 (le_max_left M₀ 1))
      exact (apply_mono hh₀ hle).trans (le_csSup (bddAbove_range_inf_nsmul hh₀ zM e.1) ⟨M, rfl⟩)
    refine (Metric.tendsto_nhds.mp hzM_lim (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hdiff_le : |ofOrderedDual (ψ n) (z - zM)| ≤ ofOrderedDual h (z - zM) := by
      have hz_sub0 : 0 ≤ z - zM := sub_nonneg.mpr inf_le_left
      have h2 := (hψ_Icc n).1 (z - zM) hz_sub0; rw [map_neg, neg_apply] at h2
      exact abs_le.mpr ⟨h2, (hψ_Icc n).2 (z - zM) hz_sub0⟩
    have htail : ofOrderedDual h (z - zM) < ε / 2 := by rw [map_sub]; linarith
    calc |ofOrderedDual (ψ n) z|
        = |ofOrderedDual (ψ n) zM + ofOrderedDual (ψ n) (z - zM)| := by
          rw [← map_add, add_sub_cancel]
      _ ≤ |ofOrderedDual (ψ n) zM| + |ofOrderedDual (ψ n) (z - zM)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hn (hdiff_le.trans_lt htail)
      _ = ε := add_halves ε
  obtain ⟨r₀, _, φ, hφ_strict, hφ_weak⟩ :=
    exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm hr_Icc
  let x (n : ℕ) : E := (r (φ (n + 1)) - r (φ n)).1
  let gSeq (n : ℕ) : OrderedDual E := ψ (φ (n + 1))
  refine ⟨x, h, 0, gSeq, fEa e / 2, ?_, ?_, hh, ⟨neg_nonpos.mpr hh, hh⟩,
    fun n ↦ hψ_Icc (φ (n + 1)), ?_, half_pos hfEa_e_pos, fun n ↦ ?_⟩
  · have hsub : Set.range x ⊆ Subtype.val '' (Set.Icc (-(2 • e)) (2 • e) : Set Ea) := by
      rintro _ ⟨n, rfl⟩; refine ⟨r (φ (n + 1)) - r (φ n), ⟨?_, ?_⟩, rfl⟩
      · calc -(2 • e) = -e - e := by rw [two_nsmul, neg_add, sub_eq_add_neg]
          _ ≤ r (φ (n + 1)) - r (φ n) := sub_le_sub (hr_Icc (φ (n + 1))).1 (hr_Icc (φ n)).2
      · calc r (φ (n + 1)) - r (φ n) ≤ e - (-e) :=
              sub_le_sub (hr_Icc (φ (n + 1))).2 (hr_Icc (φ n)).1
          _ = 2 • e := by rw [sub_neg_eq_add, two_nsmul]
    have hIcc_lwc : IsLwcSet (Subtype.val '' (Set.Icc (-(2 • e)) (2 • e) : Set Ea)) := by
      rw [isLwcSet_iff_nonneg]; intro d _ hd_mem hd_disj
      refine (2 • e).2 d hd_disj fun n ↦ ?_
      obtain ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hdw⟩ := hd_mem n
      exact hdw.trans ((sup_le hw2 (neg_le.mp hw1)).trans (le_abs_self _))
    exact hIcc_lwc.subset hsub
  · have hr_sub : Tendsto (fun n ↦ toWeakSpace ℝ Ea (r (φ (n + 1)) - r (φ n))) atTop (𝓝 0) := by
      have h1 := (hφ_weak.comp (tendsto_add_atTop_nat 1)).sub hφ_weak; rw [sub_self] at h1
      exact h1.congr fun n ↦ (map_sub (toWeakSpace ℝ Ea) (r (φ (n + 1))) (r (φ n))).symm
    have hmap := ((WeakSpace.map Ea.subtypeL).continuous.tendsto 0).comp hr_sub
    rwa [map_zero] at hmap
  · intro z; rw [map_zero, zero_apply]
    exact (hψ_wstar z).comp (hφ_strict.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  · dsimp [gSeq, x]
    rw [map_sub, hψ_eval_self (φ (n + 1)), hψ_eval_r_lt (hφ_strict (Nat.lt_succ_self n)), sub_zero]
    exact half_lt_self hfEa_e_pos
end WicksteadConstruction

section C0Factorization
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma abs_sub_apply_le_two_mul_of_mem_Icc {h g₁ g₂ : OrderedDual E}
    (hg₁ : g₁ ∈ Set.Icc (-h) h) (hg₂ : g₂ ∈ Set.Icc (-h) h) {z : E} (hz : 0 ≤ z) :
    |ofOrderedDual (g₁ - g₂) z| ≤ 2 * ofOrderedDual h z := by
  have h1 := hg₁.1 z hz; have h2 := hg₁.2 z hz; have h3 := hg₂.1 z hz; have h4 := hg₂.2 z hz
  simp only [map_neg, neg_apply, map_sub, sub_apply] at h1 h3 ⊢
  rw [abs_le]; constructor <;> linarith

omit [PosSMulMono ℝ E] in
private lemma abs_sub_apply_le_two_mul_norm_mul {h g₁ g₂ : OrderedDual E}
    (hg₁ : g₁ ∈ Set.Icc (-h) h) (hg₂ : g₂ ∈ Set.Icc (-h) h) (z : E) :
    |ofOrderedDual (g₁ - g₂) z| ≤ 2 * ‖h‖ * ‖z‖ := by
  have hp := abs_sub_apply_le_two_mul_of_mem_Icc hg₁ hg₂ (posPart_nonneg z)
  have hn := abs_sub_apply_le_two_mul_of_mem_Icc hg₁ hg₂ (negPart_nonneg z)
  calc |ofOrderedDual (g₁ - g₂) z|
      = |ofOrderedDual (g₁ - g₂) z⁺ - ofOrderedDual (g₁ - g₂) z⁻| := by
        rw [← map_sub, posPart_sub_negPart]
    _ ≤ 2 * ofOrderedDual h z⁺ + 2 * ofOrderedDual h z⁻ := (abs_sub _ _).trans (add_le_add hp hn)
    _ = 2 * ofOrderedDual h |z| := by rw [← mul_add, ← map_add, posPart_add_negPart]
    _ ≤ 2 * (‖h‖ * ‖|z|‖) := mul_le_mul_of_nonneg_left
        ((Real.le_norm_self _).trans ((ofOrderedDual h).le_opNorm |z|)) (by norm_num)
    _ = 2 * ‖h‖ * ‖z‖ := by rw [norm_abs_eq_norm, mul_assoc]

omit [PosSMulMono ℝ E] in
/-- **Wickstead's $c_0$-operator** $S : E \toL[\mathbb{R}] C_0(\mathbb{N}, \mathbb{R})$ sending
$z \mapsto ((g - g_n)(z))_{n \in \mathbb{N}}$. -/
noncomputable def wicksteadC0Op (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E)
    (hg : g ∈ Set.Icc (-h) h) (hgSeq : ∀ n, gSeq n ∈ Set.Icc (-h) h)
    (hwstar : ∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop
      (𝓝 (ofOrderedDual g z))) : E →L[ℝ] C₀(ℕ, ℝ) :=
  have hc0 (z : E) : Tendsto (fun n : ℕ ↦ ofOrderedDual (g - gSeq n) z) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa [sub_self, map_sub, sub_apply] using
      (tendsto_const_nhds (x := ofOrderedDual g z)).sub (hwstar z)
  LinearMap.mkContinuous {
      toFun := fun z ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun n ↦ ofOrderedDual (g - gSeq n) z) (hc0 z)
      map_add' := fun z₁ z₂ ↦ by ext n; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]; ring
      map_smul' := fun c z ↦ by ext n; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete] }
    (2 * ‖h‖) fun z ↦ (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun n ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        Real.norm_eq_abs] using abs_sub_apply_le_two_mul_norm_mul hg (hgSeq n) z

omit [PosSMulMono ℝ E] in
@[simp, grind =]
theorem wicksteadC0Op_apply_apply (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E)
    (hg : g ∈ Set.Icc (-h) h) (hgSeq : ∀ n, gSeq n ∈ Set.Icc (-h) h)
    (hwstar : ∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop
      (𝓝 (ofOrderedDual g z))) (z : E) (n : ℕ) :
    wicksteadC0Op h g gSeq hg hgSeq hwstar z n = ofOrderedDual (g - gSeq n) z := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ ofOrderedDual (g - gSeq k) z) _ n = _
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Summability and partial-sum norm bound for `∑' n, α n • ySeq n` on `α : C₀(ℕ, ℝ)`. -/
theorem summable_smul_of_disjoint_le [CompleteSpace F] {y : F} {ySeq : ℕ → F} (hy0 : 0 ≤ y)
    (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) (α : C₀(ℕ, ℝ)) :
    Summable (fun n ↦ α n • ySeq n) ∧ ∀ s : Finset ℕ, ‖∑ n ∈ s, α n • ySeq n‖ ≤ ‖y‖ * ‖α‖ := by
  have hfin_bound (s : Finset ℕ) {C : ℝ} (hC : 0 ≤ C) (hαC : ∀ n ∈ s, |α n| ≤ C) :
      ‖∑ n ∈ s, α n • ySeq n‖ ≤ C * ‖y‖ := by
    rw [← norm_abs_eq_norm,
      abs_sum_smul_eq_sum_abs_smul_of_pairwise_disjoint (fun n ↦ (hySeq n).1) hdisj]
    have hle : ∑ n ∈ s, |α n| • ySeq n ≤ C • y := calc
      ∑ n ∈ s, |α n| • ySeq n ≤ ∑ n ∈ s, C • ySeq n :=
        Finset.sum_le_sum fun n hn ↦ smul_le_smul_of_nonneg_right (hαC n hn) (hySeq n).1
      _ = C • ∑ n ∈ s, ySeq n := (Finset.smul_sum).symm
      _ ≤ C • y := smul_le_smul_of_nonneg_left
          (sum_le_of_pairwise_disjoint_nonneg hy0 hySeq hdisj s).2.2 hC
    exact (norm_le_norm_of_nonneg_of_le
      (Finset.sum_nonneg fun n _ ↦ smul_nonneg (abs_nonneg _) (hySeq n).1) hle).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hC])
  refine ⟨summable_iff_cauchySeq_finset.mpr (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_), fun s ↦ ?_⟩
  · have hδ : 0 < ε / (‖y‖ + 1) := div_pos hε (by positivity)
    have hlim : Tendsto α atTop (𝓝 0) := by rw [← Nat.cofinite_eq_atTop]; exact α.tendsto_cofinite
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim _ hδ)
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sdiff hs, add_sub_cancel_right]
    have hbound := hfin_bound (s \ Finset.range N) hδ.le fun n hn ↦ by
      have hmem := (Finset.mem_sdiff.mp hn).2; rw [Finset.mem_range, not_lt] at hmem
      simpa [Real.dist_eq] using (hN n hmem).le
    exact hbound.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one ‖y‖) hδ).trans_eq
      (div_mul_cancel₀ ε (by positivity)))
  · rw [mul_comm]
    exact hfin_bound s (norm_nonneg α) fun n _ ↦ Real.norm_eq_abs (α n) ▸ α.norm_coe_le_norm n

/-- **The disjoint series operator** $R : C_0(\mathbb{N}, \mathbb{R}) \toL[\mathbb{R}] F$ sending
$\alpha \mapsto \sum_{n=0}^\infty \alpha_n y_n$. -/
noncomputable def disjointSeriesC0Op [CompleteSpace F] (y : F) (ySeq : ℕ → F) (hy0 : 0 ≤ y)
    (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) : C₀(ℕ, ℝ) →L[ℝ] F :=
  LinearMap.mkContinuous {
      toFun := fun α ↦ ∑' n, α n • ySeq n
      map_add' := fun α β ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_smul_of_disjoint_le hy0 hySeq hdisj α).1.tsum_add
          (summable_smul_of_disjoint_le hy0 hySeq hdisj β).1
      map_smul' := fun c α ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_smul_of_disjoint_le hy0 hySeq hdisj α).1.tsum_const_smul c }
    ‖y‖ fun α ↦
      le_of_tendsto' (summable_smul_of_disjoint_le hy0 hySeq hdisj α).1.hasSum.tendsto_sum_nat.norm
        fun M ↦ (summable_smul_of_disjoint_le hy0 hySeq hdisj α).2 (Finset.range M)

@[simp, grind =]
theorem disjointSeriesC0Op_apply [CompleteSpace F] (y : F) (ySeq : ℕ → F) (hy0 : 0 ≤ y)
    (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) (α : C₀(ℕ, ℝ)) :
    disjointSeriesC0Op y ySeq hy0 hySeq hdisj α = ∑' n, α n • ySeq n := by rfl

/-- Coordinate lower bound `|α n| * ‖ySeq n‖ ≤ ‖disjointSeriesC0Op y ySeq hy0 hySeq hdisj α‖`. -/
theorem abs_mul_norm_le_norm_disjointSeriesC0Op [CompleteSpace F] (y : F) (ySeq : ℕ → F)
    (hy0 : 0 ≤ y) (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) (α : C₀(ℕ, ℝ)) (n : ℕ) :
    |α n| * ‖ySeq n‖ ≤ ‖disjointSeriesC0Op y ySeq hy0 hySeq hdisj α‖ := by
  have hnorm_lim : Tendsto (fun M ↦ ‖∑ k ∈ Finset.range M, α k • ySeq k‖) atTop
      (𝓝 ‖disjointSeriesC0Op y ySeq hy0 hySeq hdisj α‖) := by
    rw [disjointSeriesC0Op_apply]
    exact (summable_smul_of_disjoint_le hy0 hySeq hdisj α).1.hasSum.tendsto_sum_nat.norm
  refine ge_of_tendsto hnorm_lim <| Filter.eventually_atTop.mpr ⟨n + 1, fun M hM ↦ ?_⟩
  have h1 : |α n| * ‖ySeq n‖ = ‖|α n| • ySeq n‖ := by
    rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
  rw [h1, ← norm_abs_eq_norm (∑ k ∈ Finset.range M, α k • ySeq k),
    abs_sum_smul_eq_sum_abs_smul_of_pairwise_disjoint (fun k ↦ (hySeq k).1) hdisj]
  exact norm_le_norm_of_nonneg_of_le (smul_nonneg (abs_nonneg _) (hySeq n).1)
    (Finset.single_le_sum (fun k _ ↦ smul_nonneg (abs_nonneg _) (hySeq k).1)
      (Finset.mem_range.mpr hM))

omit [NormedSpace ℝ F] [PosSMulMono ℝ F] in
private lemma le_of_tendsto_norm_of_forall_le {u : ℕ → F} {u₀ v : F}
    (hlim : Tendsto u atTop (𝓝 u₀)) (hle : ∀ n, u n ≤ v) : u₀ ≤ v := by
  have hdiff_lim : Tendsto (fun n ↦ ‖u₀ - u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa [sub_self] using (tendsto_const_nhds (x := u₀)).sub hlim)
  refine sub_nonpos.mp ((le_posPart (u₀ - v)).trans_eq (norm_le_zero_iff.mp
    (ge_of_tendsto' hdiff_lim fun n ↦ ?_)))
  have h1 : u₀ - v ≤ |u₀ - u n| := ((le_add_of_nonneg_right (sub_nonneg.mpr (hle n))).trans_eq
    (sub_add_sub_cancel u₀ v (u n))).trans (le_abs_self _)
  exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) (sup_le h1 (abs_nonneg _))).trans_eq
    (norm_abs_eq_norm _)

omit [PosSMulMono ℝ E] in
/-- Order-domination and regularity of the composed Wickstead operator `T = R.comp S`. -/
theorem wicksteadComposite_bounds_and_isRegularOp [CompleteSpace F]
    (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E)
    (hh : 0 ≤ h) (hg : g ∈ Set.Icc (-h) h) (hgSeq : ∀ n, gSeq n ∈ Set.Icc (-h) h)
    (hwstar : ∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop (𝓝 (ofOrderedDual g z)))
    (y : F) (ySeq : ℕ → F) (hy0 : 0 ≤ y) (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) :
    let T : E →L[ℝ] F :=
      (disjointSeriesC0Op y ySeq hy0 hySeq hdisj).comp (wicksteadC0Op h g gSeq hg hgSeq hwstar)
    let rankOneOp : E →L[ℝ] F := (ofOrderedDual h).smulRight y
    (∀ ⦃z : E⦄, 0 ≤ z →
      0 ≤ (T + (2 : ℝ) • rankOneOp) z ∧ (T + (2 : ℝ) • rankOneOp) z ≤ ((4 : ℝ) • rankOneOp) z) ∧
      T.IsRegularOp := by
  intro T rankOneOp
  have hbounds ⦃z : E⦄ (hz : 0 ≤ z) :
      -((2 : ℝ) • rankOneOp z) ≤ T z ∧ T z ≤ (2 : ℝ) • rankOneOp z := by
    let α : C₀(ℕ, ℝ) := wicksteadC0Op h g gSeq hg hgSeq hwstar z
    have hlim : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, α k • ySeq k) atTop (𝓝 (T z)) := by
      change Tendsto _ atTop (𝓝 (disjointSeriesC0Op y ySeq hy0 hySeq hdisj α))
      rw [disjointSeriesC0Op_apply]
      exact (summable_smul_of_disjoint_le hy0 hySeq hdisj α).1.hasSum.tendsto_sum_nat
    have hα_le (k : ℕ) : |α k| ≤ 2 * ofOrderedDual h z := by
      dsimp [α]; rw [wicksteadC0Op_apply_apply]
      exact abs_sub_apply_le_two_mul_of_mem_Icc hg (hgSeq k) hz
    have hsum_le (c : ℕ → ℝ) (hc : ∀ k, c k ≤ 2 * ofOrderedDual h z) (M : ℕ) :
        ∑ k ∈ Finset.range M, c k • ySeq k ≤ (2 : ℝ) • rankOneOp z := calc
      ∑ k ∈ Finset.range M, c k • ySeq k
          ≤ ∑ k ∈ Finset.range M, (2 * ofOrderedDual h z) • ySeq k :=
            Finset.sum_le_sum fun k _ ↦ smul_le_smul_of_nonneg_right (hc k) (hySeq k).1
      _ = (2 * ofOrderedDual h z) • ∑ k ∈ Finset.range M, ySeq k := (Finset.smul_sum).symm
      _ ≤ (2 * ofOrderedDual h z) • y := smul_le_smul_of_nonneg_left
            (sum_le_of_pairwise_disjoint_nonneg hy0 hySeq hdisj (Finset.range M)).2.2
            (mul_nonneg (by norm_num) (hh z hz))
      _ = (2 : ℝ) • rankOneOp z := by dsimp [rankOneOp]; rw [mul_smul]
    have hlower (M : ℕ) : -∑ k ∈ Finset.range M, α k • ySeq k ≤ (2 : ℝ) • rankOneOp z := by
      rw [← Finset.sum_neg_distrib,
        Finset.sum_congr rfl fun k _ ↦ (neg_smul (α k) (ySeq k)).symm]
      exact hsum_le (fun k ↦ -α k) (fun k ↦ (neg_le_abs _).trans (hα_le k)) M
    exact ⟨neg_le.mp (le_of_tendsto_norm_of_forall_le hlim.neg hlower),
      le_of_tendsto_norm_of_forall_le hlim (hsum_le α fun k ↦ (le_abs_self _).trans (hα_le k))⟩
  have hdom ⦃z : E⦄ (hz : 0 ≤ z) :
      0 ≤ (T + (2 : ℝ) • rankOneOp) z ∧ (T + (2 : ℝ) • rankOneOp) z ≤ ((4 : ℝ) • rankOneOp) z := by
    obtain ⟨hl, hu⟩ := hbounds hz
    refine ⟨by rw [add_apply, smul_apply]; exact neg_le_iff_add_nonneg.mp hl, ?_⟩
    change T z + (2 : ℝ) • rankOneOp z ≤ (4 : ℝ) • rankOneOp z
    rw [show (4 : ℝ) • rankOneOp z = (2 : ℝ) • rankOneOp z + (2 : ℝ) • rankOneOp z by
      rw [← add_smul]; norm_num]
    exact add_le_add hu le_rfl
  exact ⟨hdom, ⟨T + (2 : ℝ) • rankOneOp, (2 : ℝ) • rankOneOp, fun _ hz ↦ (hdom hz).1,
    fun z hz ↦ smul_nonneg (by norm_num) (smul_nonneg (hh z hz) hy0), by abel⟩⟩

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] in
/-- Every rank-one operator `f.smulRight y : E →L[ℝ] F` is Dunford–Pettis and hence `Lwcc`. -/
theorem isLwccOp_smulRight (f : StrongDual ℝ E) (y : F) : IsLwccOp (f.smulRight y) := by
  refine IsLwccOp.of_isDunfordPettis (ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.mpr ?_)
  intro x hx_weak
  have hx0 : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    simpa using hx_weak
  simpa using ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx0) f).smul_const y

omit [PosSMulMono ℝ E] in
/-- The dual adjoint `OrderedDual.dualMap T` of `T = R.comp S` factors through `ℓ¹`, so by Schur's
theorem on `ℓ¹` it is a Dunford–Pettis operator and hence `Lwcc`. -/
theorem isDunfordPettis_and_isLwccOp_dualMap_wicksteadComposite [CompleteSpace F]
    (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E)
    (hg : g ∈ Set.Icc (-h) h) (hgSeq : ∀ n, gSeq n ∈ Set.Icc (-h) h)
    (hwstar : ∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop (𝓝 (ofOrderedDual g z)))
    (y : F) (ySeq : ℕ → F) (hy0 : 0 ≤ y) (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n)) :
    let T : E →L[ℝ] F :=
      (disjointSeriesC0Op y ySeq hy0 hySeq hdisj).comp (wicksteadC0Op h g gSeq hg hgSeq hwstar)
    (OrderedDual.dualMap T).IsDunfordPettis ∧ IsLwccOp (OrderedDual.dualMap T) := by
  intro T
  let S := wicksteadC0Op h g gSeq hg hgSeq hwstar
  let R := disjointSeriesC0Op y ySeq hy0 hySeq hdisj
  let e : lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] OrderedDual C₀(ℕ, ℝ) :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).trans toOrderedDual
  let U : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] OrderedDual E :=
    (OrderedDual.dualMap S).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hfact : OrderedDual.dualMap T =
      U.comp (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (OrderedDual.dualMap R)) := by
    ext ψ z; simp [U, T, S, R, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hT_dp : (OrderedDual.dualMap T).IsDunfordPettis :=
    hfact ▸ (lp.isDunfordPettis_one U).comp_clm _
  exact ⟨hT_dp, IsLwccOp.of_isDunfordPettis hT_dp⟩

omit [PosSMulMono ℝ E] in
/-- Non-`Lwcc` property of the composed Wickstead operator `T` and its positive translation
`S_dom = T + (2 : ℝ) • (OrderedDual.ofOrderedDual h).smulRight y`. -/
theorem not_isLwccOp_wicksteadComposite [CompleteSpace F]
    {x : ℕ → E} (hx_lwc : IsLwcSet (Set.range x))
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0))
    (h g : OrderedDual E) (gSeq : ℕ → OrderedDual E)
    (hg : g ∈ Set.Icc (-h) h) (hgSeq : ∀ n, gSeq n ∈ Set.Icc (-h) h)
    (hwstar : ∀ z : E, Tendsto (fun n ↦ ofOrderedDual (gSeq n) z) atTop (𝓝 (ofOrderedDual g z)))
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ n, ε < ofOrderedDual (gSeq n) (x n))
    (y : F) (ySeq : ℕ → F) (hy0 : 0 ≤ y) (hySeq : ∀ n, 0 ≤ ySeq n ∧ ySeq n ≤ y)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (ySeq m) (ySeq n))
    (hynorm : ∀ n, ‖ySeq n‖ = 1) :
    let T : E →L[ℝ] F :=
      (disjointSeriesC0Op y ySeq hy0 hySeq hdisj).comp (wicksteadC0Op h g gSeq hg hgSeq hwstar)
    let rankOneOp : E →L[ℝ] F := (ofOrderedDual h).smulRight y
    ¬ IsLwccOp T ∧ ¬ IsLwccOp (T + (2 : ℝ) • rankOneOp) := by
  intro T rankOneOp
  have hnotT : ¬ IsLwccOp T := by
    intro hLwcc
    have hT_norm0 := tendsto_zero_iff_norm_tendsto_zero.mp (isLwccOp_iff.mp hLwcc x hx_lwc hx_weak)
    have hg_zero : Tendsto (fun n ↦ ofOrderedDual g (x n)) atTop (𝓝 0) := by
      have hx0 : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
        simpa using hx_weak
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx0) (ofOrderedDual g)
    have hbound (n : ℕ) : |ofOrderedDual (g - gSeq n) (x n)| ≤ ‖T (x n)‖ := by
      simpa [T, hynorm n] using abs_mul_norm_le_norm_disjointSeriesC0Op y ySeq hy0 hySeq hdisj
        (wicksteadC0Op h g gSeq hg hgSeq hwstar (x n)) n
    have hsub0 : Tendsto (fun n ↦ ofOrderedDual (g - gSeq n) (x n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) hbound hT_norm0)
    have hgSeq0 : Tendsto (fun n ↦ ofOrderedDual (gSeq n) (x n)) atTop (𝓝 0) := by
      have h1 := hg_zero.sub hsub0; rw [sub_zero] at h1
      exact h1.congr fun n ↦ by rw [map_sub, sub_apply, sub_sub_cancel]
    linarith [ge_of_tendsto' hgSeq0 fun n ↦ (hsep n).le]
  refine ⟨hnotT, fun hS ↦ hnotT ?_⟩
  have hR : IsLwccOp ((2 : ℝ) • rankOneOp) := (isLwccOp_smulRight (ofOrderedDual h) y).smul 2
  simpa using hS.sub hR
end C0Factorization

end Papers.arxiv_2404_03668

end
