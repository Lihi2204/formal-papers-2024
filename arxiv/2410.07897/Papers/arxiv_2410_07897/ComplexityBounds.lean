module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator
public import Papers.arxiv_2410_07897.DegenerateTrellis
public import Papers.arxiv_2410_07897.CSSCodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Viterbi / Sum-Product Operation Counts and Stabilizer Complexity Bounds

Formalizes the Section 4 (`L430`) Viterbi operation counts, the exact past/future subgroup
parameterization of minimal multi-goal coset trellises, and the Section 6.3 (`L1190`, `eq:bound2`,
`thm:complexity` (`eq:upV`, `eq:upE`, `eq:upcomp`), and the `3n / 11` improvement ratio) stabilizer
decoding complexity bounds of Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`), along
with reusable `subgroupJointCode` complexity helpers.

## Main results
- `viterbiAddCount`, `viterbiSelCount`, `viterbiOpCount` (§4, `L430`): exact operation counts
  `|E|`, `|E| - |V| + 1`, and `2|E| - |V| + 1` of Viterbi DP on reduced rooted trellises.
- `sumProdMulCount`, `sumProdAddCount`, `sumProdOpCount` (§6.3, `L1190`): exact operation counts
  `|E|`, `|E| - |V| + 1`, and `2|E| - |V| + 1` of sum-product DP on reduced rooted trellises.
- `pastSubgroup`, `futSubgroup`, `jointCanonicalTrellis_subgroup_card_V`,
  `jointCanonicalTrellis_subgroup_card_E`, `isMinimalJoint_subgroup_iff_isReduced_isBiproper`:
  exact past/future subgroup parameterization and layer/section cardinalities for coset joint codes.
- `stabilizer_minimal_bound2`, `stabilizer_minimal_numVertices_le`,
  `stabilizer_minimal_numEdges_le`, `stabilizer_minimal_complexity_le`,
  `stabilizer_minimal_improvement_gt`: layer bound `eq:bound2`, `thm:complexity` (`eq:upV`,
  `eq:upE`, `eq:upcomp`) for all `n, k`, and the `3n / 11` improvement over exhaustive search.

## Formalization notes
- In §4 (`L430`), the Viterbi addition count is stated as `|V|`; because each incoming edge adds
  a branch metric (`viterbiAddCount`), the exact count is `|E|` additions (`|E| - |V| + 1`
  binary selections, `2|E| - |V| + 1` operations total).
- In §6.3 (`L1193`), the goal-layer vertex count is stated as `|V_n| = 2 ^ (n + k)`, which fails
  when `k < n` (true count `|V_n| = 2 ^ (2 * k) = 4 ^ k` by `stabilizer_minimal_card_endpoints`),
  though `eq:bound2` still holds.
-/

public section

namespace Papers.arxiv_2410_07897

open Function

universe u u'

/-! ## 1. Viterbi / Sum-Product Operation Counts and Trellis Step Bounds -/

section OperationCountsAndSteps

lemma trellis_numVertices_eq {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    T.numVertices = ∑ t : Fin (n + 1), Fintype.card (T.V t) := rfl
lemma trellis_numEdges_eq {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    T.numEdges = ∑ t : Fin n, (T.E t).card := rfl

/-- Number of edges entering vertex `v` in section `t`. -/
@[expose] def trellisInDeg {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) (t : Fin n)
    (v : T.V t.succ) : ℕ :=
  ((T.E t).filter (fun e ↦ e.2.1 = v)).card
theorem trellisInDeg_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) (t : Fin n)
    (v : T.V t.succ) : trellisInDeg T t v = ((T.E t).filter (fun e ↦ e.2.1 = v)).card := rfl

/-- Total multiplications performed by `sumProdDP` across all sections of `T`. -/
@[expose] def sumProdMulCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  ∑ t : Fin n, ∑ v : T.V t.succ, trellisInDeg T t v
/-- Total additions performed by `sumProdDP` across all sections of `T`. -/
@[expose] def sumProdAddCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  ∑ t : Fin n, ∑ v : T.V t.succ, (trellisInDeg T t v - 1)
/-- Total real arithmetic operations performed by `sumProdDP` on `T`. -/
@[expose] def sumProdOpCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  sumProdMulCount T + sumProdAddCount T

theorem sumProdMulCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    sumProdMulCount T = ∑ t : Fin n, ∑ v : T.V t.succ, trellisInDeg T t v := rfl
theorem sumProdAddCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    sumProdAddCount T = ∑ t : Fin n, ∑ v : T.V t.succ, (trellisInDeg T t v - 1) := rfl
theorem sumProdOpCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    sumProdOpCount T = sumProdMulCount T + sumProdAddCount T := rfl

private lemma sum_trellisInDeg {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) (t : Fin n) :
    ∑ v : T.V t.succ, trellisInDeg T t v = (T.E t).card := by
  simpa [trellisInDeg_def] using
    Finset.sum_card_fiberwise_eq_card_filter (T.E t) Finset.univ (fun e ↦ e.2.1)

theorem sumProdMulCount_eq {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    sumProdMulCount T = T.numEdges := Finset.sum_congr rfl fun t _ ↦ sum_trellisInDeg T t

private lemma trellisInDeg_pos_of_isReduced {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hR : T.IsReduced) (t : Fin n) (v : T.V t.succ) : 1 ≤ trellisInDeg T t v :=
  let ⟨p, hp⟩ := hR t.succ v
  Finset.card_pos.mpr ⟨(p.verts t.castSucc, p.verts t.succ, p.word t),
    Finset.mem_filter.mpr ⟨p.edge_mem t, hp⟩⟩

theorem numVertices_le_numEdges_add_one {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hR : T.IsReduced) :
    T.numVertices ≤ T.numEdges + 1 := by
  rw [trellis_numVertices_eq, Fin.sum_univ_succ, hRoot, trellis_numEdges_eq, add_comm 1]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun t _ ↦ ?_) 1
  calc Fintype.card (T.V t.succ) = ∑ _ : T.V t.succ, 1 := by simp
    _ ≤ ∑ v : T.V t.succ, trellisInDeg T t v :=
        Finset.sum_le_sum fun v _ ↦ trellisInDeg_pos_of_isReduced hR t v
    _ = (T.E t).card := sum_trellisInDeg T t

theorem sumProdAddCount_eq {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hR : T.IsReduced) :
    sumProdAddCount T = T.numEdges + 1 - T.numVertices ∧
      (sumProdAddCount T : ℤ) = T.numEdges - T.numVertices + 1 := by
  have hsum : sumProdAddCount T + ∑ t : Fin n, Fintype.card (T.V t.succ) = T.numEdges := by
    rw [sumProdAddCount_def, ← Finset.sum_add_distrib, trellis_numEdges_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show Fintype.card (T.V t.succ) = ∑ _ : T.V t.succ, 1 from by simp,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun v _ ↦
      Nat.sub_add_cancel (trellisInDeg_pos_of_isReduced hR t v)).trans (sum_trellisInDeg T t)
  have hV : T.numVertices = 1 + ∑ t : Fin n, Fintype.card (T.V t.succ) := by
    rw [trellis_numVertices_eq, Fin.sum_univ_succ, hRoot]
  have h1Z := congrArg (Nat.cast (R := ℤ))
    (show sumProdAddCount T + T.numVertices = T.numEdges + 1 by rw [← hsum, hV]; omega)
  push_cast at h1Z; exact ⟨by omega, by omega⟩

theorem sumProdOpCount_eq {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hR : T.IsReduced) :
    sumProdOpCount T = 2 * T.numEdges + 1 - T.numVertices ∧
      (sumProdOpCount T : ℤ) = 2 * T.numEdges - T.numVertices + 1 := by
  have ⟨hAddN, _⟩ := sumProdAddCount_eq hRoot hR
  have := numVertices_le_numEdges_add_one hRoot hR
  rw [sumProdOpCount_def, sumProdMulCount_eq]; exact ⟨by rw [hAddN]; omega, by push_cast; omega⟩

/-- Total additions performed by `viterbiCostDP` across all sections of `T`. -/
@[expose] def viterbiAddCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  ∑ t : Fin n, ∑ v : T.V t.succ, trellisInDeg T t v
/-- Total binary selections performed by `viterbiCostDP` across all sections of `T`. -/
@[expose] def viterbiSelCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  ∑ t : Fin n, ∑ v : T.V t.succ, (trellisInDeg T t v - 1)
/-- Total real arithmetic operations performed by `viterbiCostDP` on `T`. -/
@[expose] def viterbiOpCount {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) : ℕ :=
  viterbiAddCount T + viterbiSelCount T

theorem viterbiAddCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    viterbiAddCount T = ∑ t : Fin n, ∑ v : T.V t.succ, trellisInDeg T t v := rfl
theorem viterbiSelCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    viterbiSelCount T = ∑ t : Fin n, ∑ v : T.V t.succ, (trellisInDeg T t v - 1) := rfl
theorem viterbiOpCount_def {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    viterbiOpCount T = viterbiAddCount T + viterbiSelCount T := rfl

theorem viterbiAddCount_eq {n : ℕ} {A : Fin n → Type*} (T : Trellis.{u} n A) :
    viterbiAddCount T = T.numEdges := by
  rw [viterbiAddCount_def, ← sumProdMulCount_def]; exact sumProdMulCount_eq T

theorem viterbiSelCount_eq {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hR : T.IsReduced) :
    viterbiSelCount T = T.numEdges + 1 - T.numVertices ∧
      (viterbiSelCount T : ℤ) = T.numEdges - T.numVertices + 1 := by
  rw [viterbiSelCount_def, ← sumProdAddCount_def]; exact sumProdAddCount_eq hRoot hR

theorem viterbiOpCount_eq {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hR : T.IsReduced) :
    viterbiOpCount T = 2 * T.numEdges + 1 - T.numVertices ∧
      (viterbiOpCount T : ℤ) = 2 * T.numEdges - T.numVertices + 1 := by
  rw [viterbiOpCount_def, viterbiAddCount_def, viterbiSelCount_def, ← sumProdMulCount_def,
    ← sumProdAddCount_def, ← sumProdOpCount_def]
  exact sumProdOpCount_eq hRoot hR

private lemma card_V_succ_le_card_E_of_isReduced {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (hR : T.IsReduced) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card := by
  refine (Fintype.card_le_of_surjective (fun e : T.E t ↦ e.1.2.1) fun v ↦ ?_).trans_eq
    (Fintype.card_coe _)
  obtain ⟨p, hp⟩ := hR t.succ v
  exact ⟨⟨(p.verts t.castSucc, p.verts t.succ, p.word t), p.edge_mem t⟩, hp⟩

private lemma card_V_castSucc_le_card_E_of_isReduced {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (hR : T.IsReduced) (t : Fin n) :
    Fintype.card (T.V t.castSucc) ≤ (T.E t).card := by
  refine (Fintype.card_le_of_surjective (fun e : T.E t ↦ e.1.1) fun u ↦ ?_).trans_eq
    (Fintype.card_coe _)
  obtain ⟨p, hp⟩ := hR t.castSucc u
  exact ⟨⟨(p.verts t.castSucc, p.verts t.succ, p.word t), p.edge_mem t⟩, hp⟩

private lemma card_E_le_mul_of_proj {n : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    {t : Fin n} (S : Finset (A t)) (hlab : ∀ e ∈ T.E t, e.2.2 ∈ S) {V : Type u} [Fintype V]
    (proj : T.E t → V)
    (hinj : ∀ e₁ e₂ : T.E t, proj e₁ = proj e₂ → e₁.1.2.2 = e₂.1.2.2 → e₁ = e₂) :
    (T.E t).card ≤ S.card * Fintype.card V := by
  let f : T.E t → ↥S × V := fun e ↦ (⟨e.1.2.2, hlab e.1 e.2⟩, proj e)
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f
    fun e₁ e₂ h ↦ hinj e₁ e₂ (congrArg Prod.snd h) (congrArg (fun p : ↥S × V ↦ (p.1 : A t)) h)

private lemma card_E_le_mul_card_V_castSucc_of_isRightProper {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (hR : T.IsRightProper) {t : Fin n} (S : Finset (A t))
    (hlab : ∀ e ∈ T.E t, e.2.2 ∈ S) : (T.E t).card ≤ S.card * Fintype.card (T.V t.castSucc) :=
  card_E_le_mul_of_proj S hlab (fun e ↦ e.1.1) fun e₁ e₂ hv ha ↦ Subtype.ext
    (Prod.ext hv (Prod.ext (hR t _ _ _ _ e₁.2 (by rw [hv, ha]; exact e₂.2)) ha))

private lemma card_E_le_mul_card_V_succ_of_isLeftProper {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (hL : T.IsLeftProper) {t : Fin n} (S : Finset (A t))
    (hlab : ∀ e ∈ T.E t, e.2.2 ∈ S) : (T.E t).card ≤ S.card * Fintype.card (T.V t.succ) :=
  card_E_le_mul_of_proj S hlab (fun e ↦ e.1.2.1) fun e₁ e₂ hv ha ↦ Subtype.ext
    (Prod.ext (hL t _ _ _ _ e₁.2 (by rw [hv, ha]; exact e₂.2)) (Prod.ext hv ha))

private lemma card_E_le_natCard_code_of_isOneToOne {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (hR : T.IsReduced) (h1 : T.IsOneToOne)
    (S : Set ((t : Fin n) → A t)) [Finite S] (hcode : T.code = S) (t : Fin n) :
    (T.E t).card ≤ Nat.card S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let f : T.E t → S := fun e ↦ ⟨(Classical.choose (Trellis.Path.throughEdge hR t e.2)).word,
    hcode ▸ ⟨_, rfl⟩⟩
  refine (Fintype.card_coe (T.E t)).symm.trans_le
    ((Fintype.card_le_of_injective f fun e₁ e₂ h ↦ ?_).trans_eq (Nat.card_eq_fintype_card.symm))
  have hp := h1 (congrArg Subtype.val h)
  have h1s := Classical.choose_spec (Trellis.Path.throughEdge hR t e₁.2)
  have h2s := Classical.choose_spec (Trellis.Path.throughEdge hR t e₂.2)
  exact Subtype.ext (Prod.ext
    (h1s.1.symm.trans ((congrArg (fun p : T.Path ↦ p.verts t.castSucc) hp).trans h2s.1))
    (Prod.ext (h1s.2.1.symm.trans ((congrArg (fun p : T.Path ↦ p.verts t.succ) hp).trans h2s.2.1))
      (h1s.2.2.symm.trans ((congr_fun (congrArg Subtype.val h) t).trans h2s.2.2))))

end OperationCountsAndSteps

/-! ## 2. Exact Subgroup Past/Future Parameterization of Coset Joint Trellises -/

section SubgroupParameterization

/-- Past-supported stabilizer/coset subgroup `{ s ∈ H' | ∀ i ≥ t, s i = 1 }`. -/
@[expose] def pastSubgroup {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    Subgroup (Fin n → Pauli1) where
  carrier := { s ∈ H' | ∀ i : Fin n, t.1 ≤ i.1 → s i = 1 }
  one_mem' := ⟨H'.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' ha hb := ⟨H'.mul_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  inv_mem' ha := ⟨H'.inv_mem ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩

/-- Future-supported normalizer subgroup `{ w ∈ H | ∀ i < t, w i = 1 }`. -/
@[expose] def futSubgroup {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    Subgroup (Fin n → Pauli1) where
  carrier := { w ∈ H | ∀ i : Fin n, i.1 < t.1 → w i = 1 }
  one_mem' := ⟨H.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' ha hb := ⟨H.mul_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  inv_mem' ha := ⟨H.inv_mem ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩

@[simp] theorem mem_pastSubgroup_iff {n : ℕ} {H' : Subgroup (Fin n → Pauli1)}
    {t : Fin (n + 1)} {s : Fin n → Pauli1} :
    s ∈ pastSubgroup H' t ↔ s ∈ H' ∧ ∀ i : Fin n, t.1 ≤ i.1 → s i = 1 := Iff.rfl

@[simp] theorem mem_futSubgroup_iff {n : ℕ} {H : Subgroup (Fin n → Pauli1)}
    {t : Fin (n + 1)} {w : Fin n → Pauli1} :
    w ∈ futSubgroup H t ↔ w ∈ H ∧ ∀ i : Fin n, i.1 < t.1 → w i = 1 := Iff.rfl

/-- Dimension `p_t = dim (P_t)` in binary phase space. -/
@[expose] noncomputable def pastDim {n : ℕ} (H' : Subgroup (Fin n → Pauli1))
    (t : Fin (n + 1)) : ℕ :=
  Module.finrank (ZMod 2) (phaseSubmodule (pastSubgroup H' t))

/-- Dimension `f_t = dim (F_t)` in binary phase space. -/
@[expose] noncomputable def futDim {n : ℕ} (H : Subgroup (Fin n → Pauli1))
    (t : Fin (n + 1)) : ℕ :=
  Module.finrank (ZMod 2) (phaseSubmodule (futSubgroup H t))

theorem pastDim_def {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    pastDim H' t = Module.finrank (ZMod 2) (phaseSubmodule (pastSubgroup H' t)) := rfl
theorem futDim_def {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    futDim H t = Module.finrank (ZMod 2) (phaseSubmodule (futSubgroup H t)) := rfl

lemma pastSubgroup_le {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    pastSubgroup H' t ≤ H' := fun _ hs ↦ hs.1
lemma futSubgroup_le {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin (n + 1)) :
    futSubgroup H t ≤ H := fun _ hw ↦ hw.1
private lemma pastSubgroup_mono {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    pastSubgroup H' t.castSucc ≤ pastSubgroup H' t.succ :=
  fun _ hs ↦ ⟨hs.1, fun i hi ↦ hs.2 i (Nat.le_trans (Nat.le_succ _) hi)⟩
private lemma futSubgroup_anti {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    futSubgroup H t.succ ≤ futSubgroup H t.castSucc :=
  fun _ hw ↦ ⟨hw.1, fun i hi ↦ hw.2 i (Nat.lt_trans hi (Nat.lt_succ_self _))⟩
private lemma pastSubgroup_inf_futSubgroup {n : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (s t : Fin (n + 1)) (hst : s.1 ≤ t.1) : pastSubgroup H' s ⊓ futSubgroup H t = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hs, ht⟩ ↦ funext fun i ↦ if hi : i.1 < t.1 then ht.2 i hi
    else hs.2 i (Nat.le_trans hst (Nat.le_of_not_lt hi))
private lemma pastSubgroup_zero {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) :
    pastSubgroup H' 0 = ⊥ := eq_bot_iff.mpr fun _ hw ↦ funext fun i ↦ hw.2 i (Nat.zero_le _)
private lemma pastSubgroup_last {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) :
    pastSubgroup H' (Fin.last n) = H' :=
  le_antisymm (pastSubgroup_le H' _) fun _ hw ↦ ⟨hw, fun i hi ↦ absurd hi (Nat.not_le.mpr i.2)⟩
private lemma futSubgroup_zero {n : ℕ} (H : Subgroup (Fin n → Pauli1)) :
    futSubgroup H 0 = H :=
  le_antisymm (futSubgroup_le H _) fun _ hw ↦ ⟨hw, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
private lemma futSubgroup_last {n : ℕ} (H : Subgroup (Fin n → Pauli1)) :
    futSubgroup H (Fin.last n) = ⊥ := eq_bot_iff.mpr fun _ hw ↦ funext fun i ↦ hw.2 i i.2

private noncomputable def extWordOf {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (w : ↥H) :
    (t : Fin (n + 1)) → extendedAlphabet (fun _ ↦ Pauli1) m t :=
  appendTail w.1 (e.symm (QuotientGroup.mk w))

private lemma extWordOf_castSucc {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (w : ↥H) (j : Fin n) :
    extendedAlphabetCastSuccEquiv (fun _ ↦ Pauli1) m j (extWordOf e w j.castSucc) = w.1 j := by
  rw [extWordOf, appendTail_castSucc, Equiv.apply_symm_apply]

private lemma extWordOf_mem {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (w : ↥H) :
    extWordOf e w ∈ extendedJointCode (subgroupJointCode hsub e) := by
  rw [extWordOf, appendTail_mem_extendedJointCode, mem_subgroupJointCode_iff]
  exact ⟨_, (subgroupJointCode_rep_diff w.2 (e.apply_symm_apply _).symm).1,
    (mul_inv_cancel_left _ _).symm⟩

private lemma exists_word_of_mem_extendedJoint {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {c' : (t : Fin (n + 1)) → extendedAlphabet (fun _ ↦ Pauli1) m t}
    (hc' : c' ∈ extendedJointCode (subgroupJointCode hsub e)) : ∃ w : ↥H, c' = extWordOf e w := by
  rw [mem_extendedJointCode] at hc'; obtain ⟨i, ⟨h, hh, hw⟩, htail⟩ := hc'
  have hwH : initWord c' ∈ H := hw ▸ H.mul_mem (Quotient.out (e i)).2 (hsub hh)
  have hmk : QuotientGroup.mk (⟨initWord c', hwH⟩ : ↥H) = e i := by
    rw [← Quotient.out_eq (e i)]; apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
    change (initWord c')⁻¹ * (Quotient.out (e i)).1 ∈ H'
    rw [hw, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact H'.inv_mem hh
  exact ⟨⟨initWord c', hwH⟩, by
    rw [extWordOf, hmk, Equiv.symm_apply_apply, ← htail, appendTail_initWord_tailWord]⟩

private lemma futureSet_extWordOf_eq_iff {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin (n + 1)) (w₁ w₂ : ↥H) :
    futureSet (extendedJointCode (subgroupJointCode hsub e)) t.castSucc
        (prefixWord t.castSucc (extWordOf e w₁)) =
      futureSet (extendedJointCode (subgroupJointCode hsub e)) t.castSucc
        (prefixWord t.castSucc (extWordOf e w₂)) ↔
      w₁.1⁻¹ * w₂.1 ∈ pastSubgroup H' t ⊔ futSubgroup H t := by
  let Cext := extendedJointCode (subgroupJointCode hsub e)
  have hnot : ¬ (Fin.last n).1 < t.castSucc.1 := by
    simp only [Fin.val_last, Fin.val_castSucc]; omega
  refine ⟨fun hEq ↦ ?_, fun hmem ↦ ?_⟩
  · let c' := joinWord t.castSucc (prefixWord t.castSucc (extWordOf e w₂))
      (suffixWord t.castSucc (extWordOf e w₁))
    have hc' : c' ∈ Cext := by
      rw [← mem_futureSet_iff (C := Cext), ← hEq, mem_futureSet_iff, join_prefix_suffix]
      exact extWordOf_mem hsub e w₁
    obtain ⟨w', hw'⟩ := exists_word_of_mem_extendedJoint hsub e hc'
    have hinit (j : Fin n) : w'.1 j = if j.1 < t.1 then w₂.1 j else w₁.1 j := by
      rw [← extWordOf_castSucc e w' j, ← hw']
      by_cases hjt : j.1 < t.1
      · simp only [hjt, ↓reduceIte]
        dsimp only [c']
        rw [joinWord_of_lt t.castSucc _ _ (by simpa using hjt), prefixWord_def,
          extWordOf_castSucc]
      · simp only [hjt, ↓reduceIte]
        dsimp only [c']
        rw [joinWord_of_ge t.castSucc _ _ (by simpa using hjt), suffixWord_def,
          extWordOf, appendTail_castSucc, Equiv.apply_symm_apply]
    have hcos : (QuotientGroup.mk w' : ↥H ⧸ H'.subgroupOf H) = QuotientGroup.mk w₁ :=
      e.symm.injective (by
        have ht : tailWord c' = tailWord (extWordOf e w₁) := by
          dsimp only [c']
          rw [tailWord_apply_eq, joinWord_of_ge t.castSucc _ _ hnot, suffixWord_def,
            tailWord_apply_eq]
        simpa [extWordOf] using show tailWord (extWordOf e w') = tailWord (extWordOf e w₁) by
          rw [← hw', ht])
    have hs : w₁.1⁻¹ * w'.1 ∈ H' := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hcos.symm)
    rw [show w₁.1⁻¹ * w₂.1 = (w₁.1⁻¹ * w'.1) * ((w₁.1⁻¹ * w'.1)⁻¹ * (w₁.1⁻¹ * w₂.1)) by group]
    exact Subgroup.mul_mem _
      ((le_sup_left : pastSubgroup H' t ≤ _)
        ⟨hs, fun j hj ↦ by simp [hinit j, Nat.not_lt_of_ge hj]⟩)
      ((le_sup_right : _ ≤ _ ⊔ futSubgroup H t)
        ⟨H.mul_mem (H.inv_mem (hsub hs)) (H.mul_mem (H.inv_mem w₁.2) w₂.2),
          fun j hj ↦ by simp only [Pi.mul_apply, Pi.inv_apply, hinit j, hj, ↓reduceIte]; group⟩)
  · have hdir (u₁ u₂ : ↥H) (hd : u₁.1⁻¹ * u₂.1 ∈ pastSubgroup H' t ⊔ futSubgroup H t) :
        futureSet Cext t.castSucc (prefixWord t.castSucc (extWordOf e u₁)) ⊆
          futureSet Cext t.castSucc (prefixWord t.castSucc (extWordOf e u₂)) := fun f hf ↦ by
      obtain ⟨s, hs, f₀, hf₀, hm⟩ := Subgroup.mem_sup.mp hd
      obtain ⟨i, ⟨h, hh, hw⟩, ht⟩ := mem_extendedJointCode.mp (mem_futureSet_iff.mp hf)
      have htail : tailWord (joinWord t.castSucc (prefixWord t.castSucc (extWordOf e u₂)) f) =
          tailWord (joinWord t.castSucc (prefixWord t.castSucc (extWordOf e u₁)) f) := by
        rw [tailWord_apply_eq, joinWord_of_ge t.castSucc _ _ hnot, tailWord_apply_eq,
          joinWord_of_ge t.castSucc _ _ hnot]
      have hinit : initWord (joinWord t.castSucc (prefixWord t.castSucc (extWordOf e u₂)) f) =
          initWord (joinWord t.castSucc (prefixWord t.castSucc (extWordOf e u₁)) f) * s := by
        ext j; rw [Pi.mul_apply, initWord_apply_eq, initWord_apply_eq]
        by_cases hj : j.1 < t.1
        · have hjt : j.castSucc.1 < t.castSucc.1 := hj
          have hfu := congrFun hm j
          simp only [Pi.mul_apply, Pi.inv_apply, hf₀.2 j hj, mul_one] at hfu
          rw [joinWord_of_lt t.castSucc _ _ hjt, joinWord_of_lt t.castSucc _ _ hjt,
            prefixWord_def, prefixWord_def, extWordOf_castSucc, extWordOf_castSucc, hfu,
            mul_inv_cancel_left]
        · have hjt : ¬ j.castSucc.1 < t.castSucc.1 := hj
          rw [joinWord_of_ge t.castSucc _ _ hjt, joinWord_of_ge t.castSucc _ _ hjt,
            hs.2 j (Nat.le_of_not_lt hj), mul_one]
      rw [mem_futureSet_iff, mem_extendedJointCode]
      exact ⟨i, ⟨h * s, H'.mul_mem hh hs.1, by rw [hinit, hw, mul_assoc]⟩, htail.trans ht⟩
    exact le_antisymm (hdir w₁ w₂ hmem) (hdir w₂ w₁ (by
      simpa [mul_inv_rev] using (pastSubgroup H' t ⊔ futSubgroup H t).inv_mem hmem))

private noncomputable def vertQuotMap {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin (n + 1)) (w : ↥H) :
    (jointCanonicalTrellis (subgroupJointCode hsub e)).V t :=
  ⟨futureSet (extendedJointCode (subgroupJointCode hsub e)) t.castSucc
      (prefixWord t.castSucc (extWordOf e w)),
    ⟨suffixWord t.castSucc (extWordOf e w), by
      rw [mem_futureSet_iff, join_prefix_suffix]; exact extWordOf_mem hsub e w⟩, _, rfl⟩

private lemma vertQuotMap_eq_iff {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin (n + 1)) (w₁ w₂ : ↥H) :
    vertQuotMap hsub e t w₁ = vertQuotMap hsub e t w₂ ↔
      w₁.1⁻¹ * w₂.1 ∈ pastSubgroup H' t ⊔ futSubgroup H t :=
  Subtype.ext_iff.trans (futureSet_extWordOf_eq_iff hsub e t w₁ w₂)

private noncomputable def extWordPath {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (w : ↥H) :
    (jointCanonicalTrellis (subgroupJointCode hsub e)).Path where
  verts s := vertQuotMap hsub e s w
  word := w.1
  edge_mem t := by
    refine (mem_initSections_E (canonicalTrellis _)).mpr ?_; erw [mem_canonicalTrellis_E]
    refine ⟨prefixWord t.castSucc.castSucc (extWordOf e w), rfl, ?_⟩
    have hw_eq : (extendedAlphabetCastSuccEquiv (fun _ ↦ Pauli1) m t).symm (w.1 t) =
        extWordOf e w t.castSucc := by simp [extWordOf]
    change futureSet _ t.succ.castSucc (prefixWord t.succ.castSucc (extWordOf e w)) =
      futureSet _ t.castSucc.succ
        (snocPrefix t.castSucc (prefixWord t.castSucc.castSucc (extWordOf e w)) _)
    rw [hw_eq, snocPrefix_prefixWord]; rfl

private lemma word_mem_of_jointCanonical {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    (p : (jointCanonicalTrellis (subgroupJointCode hsub e)).Path) : p.word ∈ H := by
  have hm := th_joint_trellis.{0, 0} (subgroupJointCode_pos e) (subgroupJointCode_nonempty hsub e)
    (subgroupJointCode_disjoint hsub e) (isRectangularJointCode_subgroupJointCode hsub e)
  have hc : p.word ∈ (jointCanonicalTrellis (subgroupJointCode hsub e)).code := ⟨p, rfl⟩
  rwa [hm.1.code_eq_union, subgroupJointCode_union] at hc

private lemma extWordPath_verts {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {p : (jointCanonicalTrellis (subgroupJointCode hsub e)).Path} (hw : p.word ∈ H)
    (s : Fin (n + 1)) : (extWordPath hsub e ⟨p.word, hw⟩).verts s = p.verts s :=
  have hm := th_joint_trellis.{0, 0} (subgroupJointCode_pos e) (subgroupJointCode_nonempty hsub e)
    (subgroupJointCode_disjoint hsub e) (isRectangularJointCode_subgroupJointCode hsub e)
  Trellis.Path.verts_eq_of_card_V_zero_isRightProper hm.1.1 hm.2.2.1.1 rfl

private noncomputable def quotientEquivOfMap {H : Type*} [Group H] {K : Subgroup H}
    {α : Type*} (f : H → α) (hiff : ∀ w₁ w₂ : H, f w₁ = f w₂ ↔ w₁⁻¹ * w₂ ∈ K)
    (hsurj : Function.Surjective f) : (H ⧸ K) ≃ α :=
  Equiv.ofBijective
    (Quotient.lift f fun w₁ w₂ hw ↦ (hiff w₁ w₂).mpr (QuotientGroup.leftRel_apply.mp hw))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂
        (fun w₁ w₂ hw ↦ QuotientGroup.eq.mpr ((hiff w₁ w₂).mp hw)) hq,
      fun a ↦ let ⟨w, hw⟩ := hsurj a; ⟨QuotientGroup.mk w, hw⟩⟩

private noncomputable def vertQuotEquiv {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin (n + 1)) :
    (↥H ⧸ (pastSubgroup H' t ⊔ futSubgroup H t).subgroupOf H) ≃
      (jointCanonicalTrellis (subgroupJointCode hsub e)).V t :=
  quotientEquivOfMap (vertQuotMap hsub e t) (vertQuotMap_eq_iff hsub e t)
    fun v ↦
      have hm := th_joint_trellis.{0, 0} (subgroupJointCode_pos e)
        (subgroupJointCode_nonempty hsub e) (subgroupJointCode_disjoint hsub e)
        (isRectangularJointCode_subgroupJointCode hsub e)
      let ⟨p, hp⟩ := hm.2.1 t v
      ⟨⟨p.word, word_mem_of_jointCanonical hsub e p⟩,
        (extWordPath_verts hsub e (word_mem_of_jointCanonical hsub e p) t).trans hp⟩

private lemma edge_ker_iff {n : ℕ} {H' H : Subgroup (Fin n → Pauli1)} (t : Fin n)
    {d : Fin n → Pauli1} :
    (d ∈ pastSubgroup H' t.castSucc ⊔ futSubgroup H t.castSucc ∧
      d ∈ pastSubgroup H' t.succ ⊔ futSubgroup H t.succ ∧ d t = 1) ↔
      d ∈ pastSubgroup H' t.castSucc ⊔ futSubgroup H t.succ := by
  refine ⟨fun ⟨hd1, hd2, hdt⟩ ↦ ?_, fun hd ↦ ⟨(sup_le_sup le_rfl (futSubgroup_anti H t)) hd,
      (sup_le_sup (pastSubgroup_mono H' t) le_rfl) hd, ?_⟩⟩
  · obtain ⟨p₁, hp₁, f₁, hf₁, hmul1⟩ := Subgroup.mem_sup.mp hd1
    obtain ⟨p₂, hp₂, f₂, hf₂, hmul2⟩ := Subgroup.mem_sup.mp hd2
    have hdeq : d = p₁ * f₂ := funext fun j ↦ by
      rcases lt_trichotomy j.1 t.1 with hlt | heq | hgt
      · have h1 := congrFun hmul1 j; simp only [Pi.mul_apply, hf₁.2 j hlt, mul_one] at h1
        simp [← h1, hf₂.2 j (Nat.lt_trans hlt (Nat.lt_succ_self _))]
      · obtain rfl : j = t := Fin.ext heq
        rw [hdt, Pi.mul_apply, hp₁.2 j le_rfl, hf₂.2 j (Nat.lt_succ_self _), mul_one]
      · have h2 := congrFun hmul2 j; simp only [Pi.mul_apply, hp₂.2 j hgt, one_mul] at h2
        simp [← h2, hp₁.2 j (Nat.le_of_lt hgt)]
    exact hdeq ▸ Subgroup.mul_mem _ ((le_sup_left : pastSubgroup H' t.castSucc ≤ _) hp₁)
      ((le_sup_right : _ ≤ _ ⊔ futSubgroup H t.succ) hf₂)
  · obtain ⟨p, hp, f, hf, rfl⟩ := Subgroup.mem_sup.mp hd
    simp [hp.2 t le_rfl, hf.2 t (Nat.lt_succ_self _)]

private noncomputable def edgeQuotEquiv {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin n) :
    (↥H ⧸ (pastSubgroup H' t.castSucc ⊔ futSubgroup H t.succ).subgroupOf H) ≃
      (jointCanonicalTrellis (subgroupJointCode hsub e)).E t :=
  quotientEquivOfMap
    (fun w : ↥H ↦ (⟨(vertQuotMap hsub e t.castSucc w, vertQuotMap hsub e t.succ w, w.1 t),
      (extWordPath hsub e w).edge_mem t⟩ :
        (jointCanonicalTrellis (subgroupJointCode hsub e)).E t))
    (fun w₁ w₂ ↦ by
      simp only [Subtype.ext_iff, Prod.mk.injEq, vertQuotMap_eq_iff, Subgroup.mem_subgroupOf,
        Subgroup.coe_mul, Subgroup.coe_inv]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ (edge_ker_iff t).mp ⟨h1, h2, by simp [h3]⟩, fun h ↦ ?_⟩
      have hk := (edge_ker_iff t).mpr h
      exact ⟨hk.1, hk.2.1, inv_mul_eq_one.mp hk.2.2⟩)
    fun edge ↦
      have hm := th_joint_trellis.{0, 0} (subgroupJointCode_pos e)
        (subgroupJointCode_nonempty hsub e) (subgroupJointCode_disjoint hsub e)
        (isRectangularJointCode_subgroupJointCode hsub e)
      let ⟨p, hpu, hpw, hpa⟩ := Trellis.Path.throughEdge hm.2.1 t edge.2
      let hw := word_mem_of_jointCanonical hsub e p
      ⟨⟨p.word, hw⟩, Subtype.ext (Prod.ext ((extWordPath_verts hsub e hw t.castSucc).trans hpu)
        (Prod.ext ((extWordPath_verts hsub e hw t.succ).trans hpw) hpa))⟩

private lemma finrank_phaseSubmodule_sup_eq_add {n : ℕ} {P F H : Subgroup (Fin n → Pauli1)}
    (hPH : P ≤ H) (hFH : F ≤ H) (hinf : P ⊓ F = ⊥) :
    Module.finrank (ZMod 2) (phaseSubmodule (P ⊔ F)) =
      Module.finrank (ZMod 2) (phaseSubmodule P) + Module.finrank (ZMod 2) (phaseSubmodule F) ∧
      Module.finrank (ZMod 2) (phaseSubmodule P) + Module.finrank (ZMod 2) (phaseSubmodule F) ≤
        Module.finrank (ZMod 2) (phaseSubmodule H) := by
  have hbij : Function.Bijective (fun q : ↥P × ↥F ↦
      (⟨q.1.1 * q.2.1, Subgroup.mul_mem _ ((le_sup_left : P ≤ P ⊔ F) q.1.2)
        ((le_sup_right : F ≤ P ⊔ F) q.2.2)⟩ : ↥(P ⊔ F))) := by
    refine ⟨fun ⟨p₁, f₁⟩ ⟨p₂, f₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦
      let ⟨p, hp, f, hf, hpx⟩ := Subgroup.mem_sup.mp hx; ⟨(⟨p, hp⟩, ⟨f, hf⟩), Subtype.ext hpx⟩⟩
    have hval := congrArg Subtype.val heq; dsimp only at hval
    have hcomm : p₂.1⁻¹ * p₁.1 = f₂.1 * f₁.1⁻¹ := by
      calc p₂.1⁻¹ * p₁.1 = p₂.1⁻¹ * (p₁.1 * f₁.1) * f₁.1⁻¹ := by group
        _ = p₂.1⁻¹ * (p₂.1 * f₂.1) * f₁.1⁻¹ := by rw [hval]
        _ = f₂.1 * f₁.1⁻¹ := by group
    have hp : p₂.1⁻¹ * p₁.1 ∈ P ⊓ F :=
      ⟨P.mul_mem (P.inv_mem p₂.2) p₁.2, hcomm ▸ F.mul_mem f₂.2 (F.inv_mem f₁.2)⟩
    rw [hinf, Subgroup.mem_bot] at hp
    have hp12 : p₁ = p₂ := Subtype.ext (inv_mul_eq_one.mp hp).symm
    rw [hp12] at hcomm; simp only [inv_mul_cancel] at hcomm
    exact Prod.ext hp12 (Subtype.ext (mul_inv_eq_one.mp hcomm.symm).symm)
  have hcard : Nat.card ↥(P ⊔ F) = Nat.card ↥P * Nat.card ↥F := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
  simp_rw [natCard_subgroup_eq_pow_finrank] at hcard; rw [← pow_add] at hcard
  have heq := (Nat.pow_right_injective (by decide : 1 < 2)) hcard
  exact ⟨heq, heq ▸ Submodule.finrank_mono fun _ hp ↦ sup_le hPH hFH hp⟩

private lemma natCard_quotient_sup_eq {n : ℕ} {P F H : Subgroup (Fin n → Pauli1)}
    (hPH : P ≤ H) (hFH : F ≤ H) (hinf : P ⊓ F = ⊥) :
    Nat.card (↥H ⧸ (P ⊔ F).subgroupOf H) =
      2 ^ (Module.finrank (ZMod 2) (phaseSubmodule H) -
        (Module.finrank (ZMod 2) (phaseSubmodule P) +
          Module.finrank (ZMod 2) (phaseSubmodule F))) := by
  have ⟨heq, hle⟩ := finrank_phaseSubmodule_sup_eq_add hPH hFH hinf
  have h := Subgroup.card_mul_index ((P ⊔ F).subgroupOf H)
  rw [Subgroup.index_eq_card, natCard_subgroup_eq_pow_finrank H,
    Nat.card_congr (⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, (sup_le hPH hFH) x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥((P ⊔ F).subgroupOf H) ≃ ↥(P ⊔ F)),
    natCard_subgroup_eq_pow_finrank (P ⊔ F), heq] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.trans (by rw [← pow_add, Nat.add_sub_cancel' hle]))

/-- Exact layer vertex cardinality of `jointCanonicalTrellis (subgroupJointCode hsub e)`. -/
theorem jointCanonicalTrellis_subgroup_card_V {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin (n + 1)) :
    Fintype.card ((jointCanonicalTrellis (subgroupJointCode hsub e)).V t) =
      2 ^ (Module.finrank (ZMod 2) (phaseSubmodule H) - (pastDim H' t + futDim H t)) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (vertQuotEquiv hsub e t)]
  exact natCard_quotient_sup_eq (le_trans (pastSubgroup_le H' t) hsub) (futSubgroup_le H t)
    (pastSubgroup_inf_futSubgroup t t le_rfl)

/-- Exact section edge cardinality of `jointCanonicalTrellis (subgroupJointCode hsub e)`. -/
theorem jointCanonicalTrellis_subgroup_card_E {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (t : Fin n) :
    ((jointCanonicalTrellis (subgroupJointCode hsub e)).E t).card =
      2 ^ (Module.finrank (ZMod 2) (phaseSubmodule H) -
        (pastDim H' t.castSucc + futDim H t.succ)) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr (edgeQuotEquiv hsub e t)]
  exact natCard_quotient_sup_eq (le_trans (pastSubgroup_le H' t.castSucc) hsub)
    (futSubgroup_le H t.succ) (pastSubgroup_inf_futSubgroup t.castSucc t.succ (Nat.le_succ _))

/-- Minimality characterization for coset joint codes `subgroupJointCode hsub e`. -/
theorem isMinimalJoint_subgroup_iff_isReduced_isBiproper {n m : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} :
    T.IsMinimalJoint (subgroupJointCode hsub e) ↔
      T.PresentsJointCode (subgroupJointCode hsub e) ∧ T.IsReduced ∧ T.IsBiproper := by
  refine ⟨fun hMin ↦ ?_, fun ⟨hP, hR, hB⟩ ↦ (isMinimalJoint_bundle.{u, u} hP hR hB).1⟩
  have hm := th_joint_trellis.{u, 0} (subgroupJointCode_pos e) (subgroupJointCode_nonempty hsub e)
    (subgroupJointCode_disjoint hsub e) (isRectangularJointCode_subgroupJointCode hsub e)
  obtain ⟨iso⟩ := hm.2.2.2.2.1 T hMin
  exact ⟨hMin.1, iso.isReduced_iff.mp hm.2.1, iso.isBiproper_iff.mp hm.2.2.1⟩

/-- Any minimal multi-goal trellis of `subgroupJointCode hsub e` is isomorphic to
`jointCanonicalTrellis (subgroupJointCode hsub e)`. -/
theorem isMinimalJoint_subgroup_iso_canonical {n m : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub e)) :
    Nonempty (TrellisIso (jointCanonicalTrellis (subgroupJointCode hsub e)) T) :=
  (th_joint_trellis.{u, 0} (subgroupJointCode_pos e) (subgroupJointCode_nonempty hsub e)
    (subgroupJointCode_disjoint hsub e)
    (isRectangularJointCode_subgroupJointCode hsub e)).2.2.2.2.1 T hMin

private lemma finrank_phaseSubmodule_bot {n : ℕ} :
    Module.finrank (ZMod 2) (phaseSubmodule (⊥ : Subgroup (Fin n → Pauli1))) = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  rintro p hp; rw [mem_phaseSubmodule, Subgroup.mem_bot] at hp
  rw [← (phaseVecEquiv n).apply_symm_apply p, hp, phaseVecEquiv_one]

/-- `pastDim H' 0 = 0`. -/
lemma pastDim_zero {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) : pastDim H' 0 = 0 := by
  rw [pastDim_def, pastSubgroup_zero, finrank_phaseSubmodule_bot]
/-- `pastDim H' (Fin.last n) = finrank (phaseSubmodule H')`. -/
lemma pastDim_last {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) :
    pastDim H' (Fin.last n) = Module.finrank (ZMod 2) (phaseSubmodule H') := by
  rw [pastDim_def, pastSubgroup_last]
/-- `futDim H 0 = finrank (phaseSubmodule H)`. -/
lemma futDim_zero {n : ℕ} (H : Subgroup (Fin n → Pauli1)) :
    futDim H 0 = Module.finrank (ZMod 2) (phaseSubmodule H) := by
  rw [futDim_def, futSubgroup_zero]
/-- `futDim H (Fin.last n) = 0`. -/
lemma futDim_last {n : ℕ} (H : Subgroup (Fin n → Pauli1)) : futDim H (Fin.last n) = 0 := by
  rw [futDim_def, futSubgroup_last, finrank_phaseSubmodule_bot]
/-- `pastDim H'` is monotone across sections. -/
lemma pastDim_mono {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    pastDim H' t.castSucc ≤ pastDim H' t.succ :=
  Submodule.finrank_mono fun _ hp ↦ pastSubgroup_mono H' t hp
/-- `futDim H` is antitone across sections. -/
lemma futDim_anti {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    futDim H t.succ ≤ futDim H t.castSucc :=
  Submodule.finrank_mono fun _ hw ↦ futSubgroup_anti H t hw
/-- `pastDim H' t + futDim H t ≤ finrank (phaseSubmodule H)` whenever `H' ≤ H`. -/
lemma pastDim_add_futDim_le {n : ℕ} {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (t : Fin (n + 1)) : pastDim H' t + futDim H t ≤ Module.finrank (ZMod 2) (phaseSubmodule H) :=
  (finrank_phaseSubmodule_sup_eq_add (le_trans (pastSubgroup_le H' t) hsub) (futSubgroup_le H t)
    (pastSubgroup_inf_futSubgroup t t le_rfl)).2

private lemma finrank_phaseSubmodule_le_add_of_ker {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    {K K' : Subgroup (Fin n → Pauli1)} (hsub : K ≤ K') (L : phaseSubmodule K' →ₗ[ZMod 2] W)
    (hker : ∀ x : phaseSubmodule K', L x = 0 ↔ x.1 ∈ phaseSubmodule K)
    {d : ℕ} (hrng : Module.finrank (ZMod 2) W ≤ d) :
    Module.finrank (ZMod 2) (phaseSubmodule K') ≤
      Module.finrank (ZMod 2) (phaseSubmodule K) + d := by
  let eK : phaseSubmodule K ≃ₗ[ZMod 2] LinearMap.ker L :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, (hker ⟨x.1, hsub x.2⟩).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1.1, (hker y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1 := eK.finrank_eq; have h2 := L.finrank_range_add_finrank_ker
  have h3 := (Submodule.finrank_le (LinearMap.range L)).trans hrng; omega

private lemma mem_pastSubgroup_castSucc_of_succ {n : ℕ} {H' : Subgroup (Fin n → Pauli1)}
    {t : Fin n} {w : Fin n → Pauli1} (hw : w ∈ pastSubgroup H' t.succ) :
    w ∈ pastSubgroup H' t.castSucc ↔ w t = 1 :=
  ⟨fun h ↦ h.2 t le_rfl, fun ht ↦ ⟨hw.1, fun i hi ↦
    (eq_or_lt_of_le hi).elim (fun h ↦ (Fin.ext h.symm : i = t) ▸ ht) (hw.2 i)⟩⟩

private lemma mem_futSubgroup_succ_of_castSucc {n : ℕ} {H : Subgroup (Fin n → Pauli1)}
    {t : Fin n} {w : Fin n → Pauli1} (hw : w ∈ futSubgroup H t.castSucc) :
    w ∈ futSubgroup H t.succ ↔ w t = 1 :=
  ⟨fun h ↦ h.2 t (Nat.lt_succ_self _), fun ht ↦ ⟨hw.1, fun i hi ↦
    (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hw.2 i) (fun h ↦ (Fin.ext h : i = t) ▸ ht)⟩⟩

private lemma dim_step_le_two {n : ℕ} {K K' : Subgroup (Fin n → Pauli1)} (hsub : K ≤ K')
    (t : Fin n) (hker : ∀ w ∈ K', w ∈ K ↔ w t = 1) :
    Module.finrank (ZMod 2) (phaseSubmodule K') ≤
      Module.finrank (ZMod 2) (phaseSubmodule K) + 2 := by
  have h1 : ∀ a b : ZMod 2, pauli1PhaseEquiv.symm (a, b) = 1 ↔ a = 0 ∧ b = 0 := by decide
  refine finrank_phaseSubmodule_le_add_of_ker hsub
    { toFun := fun x ↦ (x.1.1 t, x.1.2 t), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } (fun ⟨x, hx⟩ ↦ ?_) (by simp)
  have h := hker ((phaseVecEquiv n).symm x) (mem_phaseSubmodule.mp hx)
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Prod.mk_eq_zero, ← h1, ← phaseVecEquiv_symm_apply]
  exact h.symm.trans mem_phaseSubmodule.symm

private lemma pastDim_step_le_two {n : ℕ} (H' : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    pastDim H' t.succ ≤ pastDim H' t.castSucc + 2 :=
  dim_step_le_two (pastSubgroup_mono H' t) t (fun _ hw ↦ mem_pastSubgroup_castSucc_of_succ hw)
private lemma futDim_step_le_two {n : ℕ} (H : Subgroup (Fin n → Pauli1)) (t : Fin n) :
    futDim H t.castSucc ≤ futDim H t.succ + 2 :=
  dim_step_le_two (futSubgroup_anti H t) t (fun _ hw ↦ mem_futSubgroup_succ_of_castSucc hw)

private lemma dim_step_le_one_of_coord {n : ℕ} {K K' : Subgroup (Fin n → Pauli1)} (hsub : K ≤ K')
    (coord : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2)
    (hker : ∀ w ∈ K', coord (phaseVecEquiv n w) = 0 ↔ w ∈ K) :
    Module.finrank (ZMod 2) (phaseSubmodule K') ≤
      Module.finrank (ZMod 2) (phaseSubmodule K) + 1 :=
  finrank_phaseSubmodule_le_add_of_ker hsub (coord.comp (Submodule.subtype _)) (fun ⟨x, hx⟩ ↦ by
    have h := hker ((phaseVecEquiv n).symm x) (mem_phaseSubmodule.mp hx)
    rw [Equiv.apply_symm_apply] at h; exact h.trans mem_phaseSubmodule.symm) (by simp)

private lemma dim_step_le_one_of_pureX {n : ℕ} {K K' : Subgroup (Fin n → Pauli1)} (hsub : K ≤ K')
    (t : Fin n) (hpure : ∀ w ∈ K', IsPureX w) (hker : ∀ w ∈ K', w ∈ K ↔ w t = 1) :
    Module.finrank (ZMod 2) (phaseSubmodule K') ≤
      Module.finrank (ZMod 2) (phaseSubmodule K) + 1 :=
  dim_step_le_one_of_coord hsub
    { toFun := fun p ↦ p.1 t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun w hw ↦ by
      rcases isPureX_iff_exists_cssXVec.mp (hpure w hw) with ⟨α, rfl⟩
      rw [hker _ hw, cssXVec_apply]
      have h0 : ∀ a : ZMod 2, (if a = 0 then Pauli1.I else .X) = 1 ↔ a = 0 := by decide
      change (phaseVecEquiv n (cssXVec α)).1 t = 0 ↔ _; rw [phaseVecEquiv_cssXVec, h0]

private lemma dim_step_le_one_of_pureZ {n : ℕ} {K K' : Subgroup (Fin n → Pauli1)} (hsub : K ≤ K')
    (t : Fin n) (hpure : ∀ w ∈ K', IsPureZ w) (hker : ∀ w ∈ K', w ∈ K ↔ w t = 1) :
    Module.finrank (ZMod 2) (phaseSubmodule K') ≤
      Module.finrank (ZMod 2) (phaseSubmodule K) + 1 :=
  dim_step_le_one_of_coord hsub
    { toFun := fun p ↦ p.2 t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun w hw ↦ by
      rcases isPureZ_iff_exists_cssZVec.mp (hpure w hw) with ⟨β, rfl⟩
      rw [hker _ hw, cssZVec_apply]
      have h0 : ∀ a : ZMod 2, (if a = 0 then Pauli1.I else .Z) = 1 ↔ a = 0 := by decide
      change (phaseVecEquiv n (cssZVec β)).2 t = 0 ↔ _; rw [phaseVecEquiv_cssZVec, h0]

lemma pastDim_step_le_one_of_pureX {n : ℕ} {H' : Subgroup (Fin n → Pauli1)}
    (hpure : ∀ w ∈ H', IsPureX w) (t : Fin n) : pastDim H' t.succ ≤ pastDim H' t.castSucc + 1 :=
  dim_step_le_one_of_pureX (pastSubgroup_mono H' t) t (fun _ hw ↦ hpure _ hw.1)
    fun _ hw ↦ mem_pastSubgroup_castSucc_of_succ hw
lemma futDim_step_le_one_of_pureX {n : ℕ} {H : Subgroup (Fin n → Pauli1)}
    (hpure : ∀ w ∈ H, IsPureX w) (t : Fin n) : futDim H t.castSucc ≤ futDim H t.succ + 1 :=
  dim_step_le_one_of_pureX (futSubgroup_anti H t) t (fun _ hw ↦ hpure _ hw.1)
    fun _ hw ↦ mem_futSubgroup_succ_of_castSucc hw
lemma pastDim_step_le_one_of_pureZ {n : ℕ} {H' : Subgroup (Fin n → Pauli1)}
    (hpure : ∀ w ∈ H', IsPureZ w) (t : Fin n) : pastDim H' t.succ ≤ pastDim H' t.castSucc + 1 :=
  dim_step_le_one_of_pureZ (pastSubgroup_mono H' t) t (fun _ hw ↦ hpure _ hw.1)
    fun _ hw ↦ mem_pastSubgroup_castSucc_of_succ hw
lemma futDim_step_le_one_of_pureZ {n : ℕ} {H : Subgroup (Fin n → Pauli1)}
    (hpure : ∀ w ∈ H, IsPureZ w) (t : Fin n) : futDim H t.castSucc ≤ futDim H t.succ + 1 :=
  dim_step_le_one_of_pureZ (futSubgroup_anti H t) t (fun _ hw ↦ hpure _ hw.1)
    fun _ hw ↦ mem_futSubgroup_succ_of_castSucc hw

end SubgroupParameterization

/-! ## 3. Monotonicity Optimization and Closed-Form Geometric Sums -/

section MonotonicityAndSums

private lemma futDim_ge_sub {n : ℕ} (f : Fin (n + 1) → ℕ) (dimH b : ℕ)
    (hf0 : f 0 = dimH) (hstep : ∀ t : Fin n, f t.castSucc ≤ f t.succ + b)
    (t : Fin (n + 1)) : dimH - b * t.1 ≤ f t := by
  induction t using Fin.induction with
  | zero => simp [hf0]
  | succ s ih =>
    have hs := hstep s; simp only [Fin.val_castSucc] at hs ih
    simp only [Fin.val_succ, mul_add, mul_one]; omega

private lemma pastDim_ge_sub {n : ℕ} (p : Fin (n + 1) → ℕ) (dimH' b : ℕ)
    (hpN : p (Fin.last n) = dimH') (hstep : ∀ t : Fin n, p t.succ ≤ p t.castSucc + b)
    (t : Fin (n + 1)) : b * t.1 - (b * n - dimH') ≤ p t := by
  suffices h : ∀ d (s : Fin (n + 1)), n - s.1 = d → b * s.1 - (b * n - dimH') ≤ p s from
    h (n - t.1) t rfl
  intro d; induction d with
  | zero =>
    intro s _; obtain rfl : s = Fin.last n := Fin.ext (by have := s.2; simp; omega)
    rw [hpN]; simp only [Fin.val_last]; omega
  | succ d ih =>
    intro s _; have hsn : s.1 < n := by omega
    have ihs := ih ⟨s.1 + 1, by omega⟩ (by simp; omega)
    have hs : p ⟨s.1 + 1, by omega⟩ ≤ p s + b := hstep ⟨s.1, hsn⟩
    simp only [mul_add, mul_one] at ihs; omega

private lemma seq_complexity_mono {n : ℕ} (p f : Fin (n + 1) → ℕ) (dimH dimH' b : ℕ)
    (hpN : p (Fin.last n) = dimH') (hf0 : f 0 = dimH) (_hbn : dimH' ≤ b * n)
    (hpmono : ∀ t : Fin n, p t.castSucc ≤ p t.succ)
    (hpstep : ∀ t : Fin n, p t.succ ≤ p t.castSucc + b)
    (hfstep : ∀ t : Fin n, f t.castSucc ≤ f t.succ + b)
    (hsum : ∀ t : Fin (n + 1), p t + f t ≤ dimH) :
    let pStar : Fin (n + 1) → ℕ := fun t ↦ b * t.1 - (b * n - dimH')
    let fStar : Fin (n + 1) → ℕ := fun t ↦ dimH - b * t.1
    (∀ t, 2 ^ (dimH - (p t + f t)) ≤ 2 ^ (dimH - (pStar t + fStar t))) ∧
    (∀ t : Fin n, 2 ^ (dimH - (p t.castSucc + f t.succ)) ≤
      2 ^ (dimH - (pStar t.castSucc + fStar t.succ))) ∧
    2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (p t.castSucc + f t.succ))) -
        ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (p t + f t)) ≤
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (pStar t.castSucc + fStar t.succ))) -
        ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (pStar t + fStar t)) := by
  intro pStar fStar
  have hp_ge := pastDim_ge_sub p dimH' b hpN hpstep
  have hf_ge := futDim_ge_sub f dimH b hf0 hfstep
  have hfStar_anti (t : Fin n) : fStar t.succ ≤ fStar t.castSucc := by
    dsimp only [fStar]; simp only [Fin.val_succ, Fin.val_castSucc, mul_add, mul_one]; omega
  refine ⟨fun t ↦ Nat.pow_le_pow_right (by decide)
      (by have := hp_ge t; have := hf_ge t; dsimp only [pStar, fStar] at *; omega),
    fun t ↦ Nat.pow_le_pow_right (by decide)
      (by have := hp_ge t.castSucc; have := hf_ge t.succ
          dsimp only [pStar, fStar] at *; omega), ?_⟩
  have hreord1 (g : Fin (n + 1) → ℕ) :
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (p t.castSucc + g t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (p t + g t)) =
        (∑ t : Fin n, (2 * (2 : ℤ) ^ (dimH - (p t.castSucc + g t.succ)) -
          (2 : ℤ) ^ (dimH - (p t.succ + g t.succ)))) - (2 : ℤ) ^ (dimH - (p 0 + g 0)) := by
    rw [Fin.sum_univ_succ (fun t ↦ (2 : ℤ) ^ (dimH - (p t + g t))),
      Finset.mul_sum, Finset.sum_sub_distrib]; ring
  have hreord2 (q : Fin (n + 1) → ℕ) :
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (q t.castSucc + fStar t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (q t + fStar t)) =
        (∑ t : Fin n, (2 * (2 : ℤ) ^ (dimH - (q t.castSucc + fStar t.succ)) -
          (2 : ℤ) ^ (dimH - (q t.castSucc + fStar t.castSucc)))) -
        (2 : ℤ) ^ (dimH - (q (Fin.last n) + fStar (Fin.last n))) := by
    rw [Fin.sum_univ_castSucc (fun t ↦ (2 : ℤ) ^ (dimH - (q t + fStar t))),
      Finset.mul_sum, Finset.sum_sub_distrib]; ring
  have hdiff_le (u u' d : ℕ) (hu : u ≤ u') :
      (2 : ℤ) * (2 : ℤ) ^ (u + d) - (2 : ℤ) ^ u ≤
        (2 : ℤ) * (2 : ℤ) ^ (u' + d) - (2 : ℤ) ^ u' := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ d := one_le_pow₀ (by decide)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hu)
      (by omega : 0 ≤ (2 : ℤ) * (2 : ℤ) ^ d - 1)
    rw [pow_add, pow_add]; linarith
  have hstep1 :
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (p t.castSucc + f t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (p t + f t)) ≤
        2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (p t.castSucc + fStar t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (p t + fStar t)) := by
    rw [hreord1 f, hreord1 fStar, show fStar 0 = f 0 by simp [fStar, hf0]]
    refine sub_le_sub_right (Finset.sum_le_sum fun t _ ↦ ?_) _
    have := hpmono t; have := hsum t.succ; have := hf_ge t.succ; dsimp only [fStar] at *
    rw [show dimH - (p t.castSucc + f t.succ) =
        (dimH - (p t.succ + f t.succ)) + (p t.succ - p t.castSucc) by omega,
      show dimH - (p t.castSucc + (dimH - b * t.succ.1)) =
        (dimH - (p t.succ + (dimH - b * t.succ.1))) + (p t.succ - p t.castSucc) by omega]
    exact hdiff_le _ _ _ (by omega)
  have hstep2 :
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (p t.castSucc + fStar t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (p t + fStar t)) ≤
        2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (pStar t.castSucc + fStar t.succ))) -
          ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (pStar t + fStar t)) := by
    rw [hreord2 p, hreord2 pStar, show pStar (Fin.last n) = p (Fin.last n) by
      dsimp only [pStar]; simp only [Fin.val_last]; rw [hpN]; omega]
    refine sub_le_sub_right (Finset.sum_le_sum fun t _ ↦ ?_) _
    have := hfStar_anti t; have := hsum t.castSucc; have := hf_ge t.castSucc
    have := hp_ge t.castSucc; dsimp only [pStar, fStar] at *
    rw [show dimH - (p t.castSucc + (dimH - b * t.succ.1)) =
        (dimH - (p t.castSucc + (dimH - b * t.castSucc.1))) +
          ((dimH - b * t.castSucc.1) - (dimH - b * t.succ.1)) by omega,
      show dimH - ((b * t.castSucc.1 - (b * n - dimH')) + (dimH - b * t.succ.1)) =
        (dimH - ((b * t.castSucc.1 - (b * n - dimH')) + (dimH - b * t.castSucc.1))) +
          ((dimH - b * t.castSucc.1) - (dimH - b * t.succ.1)) by omega]
    exact hdiff_le _ _ _ (by omega)
  exact hstep1.trans hstep2

private lemma mul_geom_range {b : ℕ} (hb : 1 ≤ b) (lo hi : ℕ) (h : lo ≤ hi) :
    (b - 1) * ∑ i ∈ Finset.Ico lo hi, b ^ i = b ^ hi - b ^ lo := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, mul_add, ih, pow_succ]
    have := Nat.pow_le_pow_right hb hk; have := Nat.le_mul_of_pos_right (b ^ k) hb
    have : (b - 1) * b ^ k = b ^ k * b - b ^ k := by rw [Nat.sub_mul, one_mul, mul_comm]
    omega

private lemma sum_fin_split {N : ℕ} (m : ℕ) (hm : m ≤ N) (f : ℕ → ℕ) :
    ∑ t : Fin N, f t.1 = ∑ i ∈ Finset.Ico 0 m, f i + ∑ i ∈ Finset.Ico m N, f i := by
  rw [Fin.sum_univ_eq_sum_range, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive f (Nat.zero_le m) hm]

private lemma sum_Ico_shift_pow (b lo hi : ℕ) :
    ∑ i ∈ Finset.Ico lo hi, b ^ (i + 1) = ∑ j ∈ Finset.Ico (lo + 1) (hi + 1), b ^ j :=
  Finset.sum_bij (fun i _ ↦ i + 1) (fun _ hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Ico] at hj ⊢; omega, by
      rw [Finset.mem_Ico] at hj; omega⟩) (fun _ _ ↦ rfl)

private lemma sum_Ico_rev_pow (b r lo hi : ℕ) (hhi : hi ≤ r + 1) :
    ∑ i ∈ Finset.Ico lo hi, b ^ (r - i) =
      ∑ j ∈ Finset.Ico (r + 1 - hi) (r + 1 - lo), b ^ j :=
  Finset.sum_bij (fun i _ ↦ r - i) (fun _ hi' ↦ by rw [Finset.mem_Ico] at hi' ⊢; omega)
    (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨r - j, by rw [Finset.mem_Ico] at hj ⊢; omega, by
      rw [Finset.mem_Ico] at hj; omega⟩) (fun _ _ ↦ rfl)

private lemma two_pow_two_mul (e : ℕ) : 2 ^ (2 * e) = 4 ^ e := by rw [pow_mul]; rfl

private lemma sum_quat_VStar (n k : ℕ) (hk : k ≤ n) :
    3 * ∑ t : Fin (n + 1), 2 ^ ((n + k) - ((2 * t.1 - (n + k)) + ((n + k) - 2 * t.1))) =
      (if Even (n + k) then 5 else 4) * 2 ^ (n + k) - 2 ^ (2 * k) - 1 := by
  let m := (n + k) / 2; have hg4 := mul_geom_range (b := 4) (by decide)
  have hsum : ∑ t : Fin (n + 1), 2 ^ ((n + k) - ((2 * t.1 - (n + k)) + ((n + k) - 2 * t.1))) =
      ∑ i ∈ Finset.Ico 0 (m + 1), 4 ^ i + ∑ i ∈ Finset.Ico (m + 1) (n + 1), 4 ^ (n + k - i) := by
    rw [sum_fin_split (m + 1) (by omega)
      (fun i ↦ 2 ^ ((n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * i))))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ ?_) <;> rw [Finset.mem_Ico] at hi <;>
      [rw [show (n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * i)) = 2 * i by omega,
        two_pow_two_mul];
       rw [show (n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * i)) = 2 * (n + k - i) by omega,
        two_pow_two_mul]]
  rw [hsum, sum_Ico_rev_pow 4 (n + k) (m + 1) (n + 1) (by omega),
    show n + k + 1 - (n + 1) = k by omega, show n + k + 1 - (m + 1) = n + k - m by omega, mul_add,
    hg4 0 (m + 1) (Nat.zero_le _), hg4 k (n + k - m) (by omega), two_pow_two_mul]
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    have : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have : 4 ^ k ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m = r by omega, show n + k - r = r by omega, show n + k = 2 * r by omega,
      two_pow_two_mul, pow_succ 4 r]; omega
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
    have : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have : 4 ^ k ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m = r by omega, show n + k - r = r + 1 by omega, hr, pow_succ 2 (2 * r),
      two_pow_two_mul, pow_succ 4 r]; omega

private lemma sum_quat_EStar (n k : ℕ) (hk : k ≤ n) :
    3 * ∑ t : Fin n, 2 ^ ((n + k) - ((2 * t.1 - (n + k)) + ((n + k) - 2 * (t.1 + 1)))) =
      (if Even (n + k) then 8 else 7) * 2 ^ (n + k) - 4 * 2 ^ (2 * k) - 4 := by
  let m := (n + k) / 2; have hg4 := mul_geom_range (b := 4) (by decide)
  rw [sum_fin_split m (by omega)
    (fun i ↦ 2 ^ ((n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1)))))]
  have hL : ∑ i ∈ Finset.Ico 0 m,
      2 ^ ((n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1)))) =
      ∑ i ∈ Finset.Ico 0 m, 4 ^ (i + 1) := Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    rw [show (n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1))) = 2 * (i + 1) by omega,
      two_pow_two_mul]
  rw [hL, sum_Ico_shift_pow 4 0 m, mul_add, hg4 1 (m + 1) (by omega), two_pow_two_mul]
  have : 4 ^ 1 ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    have hR : ∑ i ∈ Finset.Ico m n,
        2 ^ ((n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1)))) =
        ∑ i ∈ Finset.Ico m n, 4 ^ (n + k - i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      rw [show (n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1))) = 2 * (n + k - i) by omega,
        two_pow_two_mul]
    rw [hR, sum_Ico_rev_pow 4 (n + k) m n (by omega), show n + k + 1 - n = k + 1 by omega,
      show n + k + 1 - m = m + 1 by omega, hg4 (k + 1) (m + 1) (by omega)]
    have : 4 ^ (k + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show n + k = 2 * m by omega, two_pow_two_mul, pow_succ 4 m, pow_succ 4 k]; omega
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
    have hR1 : ∑ i ∈ Finset.Ico m n,
        2 ^ ((n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1)))) =
        2 ^ (n + k) + ∑ i ∈ Finset.Ico (m + 1) n, 4 ^ (n + k - i) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ m) (by omega : m < n),
        Finset.sum_Ico_succ_top (Nat.le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add]
      exact congrArg₂ (· + ·)
        (by rw [show (n + k) - ((2 * m - (n + k)) + ((n + k) - 2 * (m + 1))) = n + k by omega])
        (Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          rw [show (n + k) - ((2 * i - (n + k)) + ((n + k) - 2 * (i + 1))) =
            2 * (n + k - i) by omega, two_pow_two_mul])
    rw [hR1, sum_Ico_rev_pow 4 (n + k) (m + 1) n (by omega), show n + k + 1 - n = k + 1 by omega,
      show n + k + 1 - (m + 1) = m + 1 by omega, mul_add, hg4 (k + 1) (m + 1) (by omega)]
    have : 4 ^ (k + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show n + k = 2 * m + 1 by omega, pow_succ 2 (2 * m), two_pow_two_mul, pow_succ 4 m,
      pow_succ 4 k]; omega

lemma sum_bin_VStar (n k₁ k₂ : ℕ) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (hsum : n ≤ k₁ + k₂) :
    let a := min k₁ k₂; let c := max k₁ k₂; let k := k₁ + k₂ - n
    ∑ t : Fin (n + 1), 2 ^ (k₂ - ((t.1 - k₁) + (k₂ - t.1))) =
      (c - a + 3) * 2 ^ a - 2 ^ k - 1 := by
  intro a c k; have hc_le : c ≤ n := max_le hk₁ hk₂; have hka : k ≤ a := by dsimp [a, c, k]; omega
  have hg2 := mul_geom_range (b := 2) (by decide)
  simp only [show 2 - 1 = 1 from rfl, one_mul] at hg2
  have hsplit : ∑ t : Fin (n + 1), 2 ^ (k₂ - ((t.1 - k₁) + (k₂ - t.1))) =
      ∑ i ∈ Finset.Ico 0 a, 2 ^ i + ∑ _ ∈ Finset.Ico a (c + 1), 2 ^ a +
        ∑ i ∈ Finset.Ico (c + 1) (n + 1), 2 ^ (n + k - i) := by
    rw [sum_fin_split (c + 1) (Nat.succ_le_succ hc_le) (fun i ↦ 2 ^ (k₂ - ((i - k₁) + (k₂ - i)))),
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) (Nat.le_trans min_le_max (Nat.le_succ _))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ ?_)) (Finset.sum_congr rfl fun i hi ↦ ?_) <;>
      rw [Finset.mem_Ico] at hi <;> congr 1 <;> [dsimp [a] at hi; dsimp [a, c] at hi ⊢;
        dsimp [c, k] at hi ⊢] <;> omega
  rw [hsplit, sum_Ico_rev_pow 2 (n + k) (c + 1) (n + 1) (by dsimp [c, k]; omega),
    show n + k + 1 - (n + 1) = k by omega, show n + k + 1 - (c + 1) = a by dsimp [a, c, k]; omega,
    hg2 0 a (Nat.zero_le a), hg2 k a hka]
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_zero]
  have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
  have : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hka
  rw [show c + 1 - a = c - a + 1 by omega, add_mul, one_mul, add_mul]; omega

lemma sum_bin_EStar (n k₁ k₂ : ℕ) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (hsum : n ≤ k₁ + k₂) :
    let a := min k₁ k₂; let c := max k₁ k₂; let k := k₁ + k₂ - n
    ∑ t : Fin n, 2 ^ (k₂ - ((t.1 - k₁) + (k₂ - (t.1 + 1)))) =
      ((if k₂ ≤ k₁ then c - a else 2 * (c - a)) + 4) * 2 ^ a - 2 ^ (k + 1) - 2 := by
  intro a c k; have hc_le : c ≤ n := max_le hk₁ hk₂
  have hg2 := mul_geom_range (b := 2) (by decide)
  simp only [show 2 - 1 = 1 from rfl, one_mul] at hg2
  have hsplit : ∑ t : Fin n, 2 ^ (k₂ - ((t.1 - k₁) + (k₂ - (t.1 + 1)))) =
      ∑ i ∈ Finset.Ico 0 a, 2 ^ (i + 1) +
        (∑ _ ∈ Finset.Ico a c, if k₂ ≤ k₁ then 2 ^ a else 2 ^ (a + 1)) +
        ∑ i ∈ Finset.Ico c n, 2 ^ (n + k - i) := by
    rw [sum_fin_split c hc_le (fun i ↦ 2 ^ (k₂ - ((i - k₁) + (k₂ - (i + 1))))),
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) min_le_max]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ ?_)) (Finset.sum_congr rfl fun i hi ↦ ?_) <;>
      rw [Finset.mem_Ico] at hi
    · congr 1; dsimp [a] at hi; omega
    · split_ifs with h21 <;> dsimp only [a, c] at hi ⊢
      · rw [min_eq_right h21] at hi ⊢; rw [max_eq_left h21] at hi; congr 1; omega
      · rw [min_eq_left (Nat.le_of_not_ge h21)] at hi ⊢
        rw [max_eq_right (Nat.le_of_not_ge h21)] at hi; congr 1; omega
    · congr 1; dsimp [c, k] at hi ⊢; omega
  rw [hsplit, sum_Ico_shift_pow 2 0 a, sum_Ico_rev_pow 2 (n + k) c n (by dsimp [c, k]; omega),
    show n + k + 1 - n = k + 1 by omega, show n + k + 1 - c = a + 1 by dsimp [a, c, k]; omega,
    hg2 1 (a + 1) (by omega), hg2 (k + 1) (a + 1) (by dsimp [a, c, k]; omega)]
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_one]
  have h2a : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow (by omega) 2
  have hka1 : 2 ^ (k + 1) ≤ 2 ^ (a + 1) :=
    Nat.pow_le_pow_right (by decide) (by dsimp [a, k]; omega)
  rw [pow_succ 2 a] at h2a hka1 ⊢
  split_ifs <;> [simp only [add_mul];
    rw [show (c - a) * (2 ^ a * 2) = 2 * (c - a) * 2 ^ a by ring, add_mul]] <;> omega

end MonotonicityAndSums

/-! ## 4. General Stabilizer Minimal Multi-Goal Trellis Complexity (`thm:complexity`) -/

section StabilizerComplexity

lemma trellisIso_card_E {n : ℕ} {A : Fin n → Type*} {T₁ : Trellis.{u} n A}
    {T₂ : Trellis.{u'} n A} (e : TrellisIso T₁ T₂) (t : Fin n) :
    (T₁.E t).card = (T₂.E t).card :=
  Finset.card_bij' (fun x _ ↦ (e.vertEquiv t.castSucc x.1, e.vertEquiv t.succ x.2.1, x.2.2))
    (fun y _ ↦ ((e.vertEquiv t.castSucc).symm y.1, (e.vertEquiv t.succ).symm y.2.1, y.2.2))
    (fun _ hx ↦ (e.edge_iff t _ _ _).mp hx)
    (fun _ hy ↦ (e.edge_iff t _ _ _).mpr (by simpa using hy))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

lemma minimal_bound_of_step {n k B : ℕ} {A : Fin n → Type*} {T : Trellis.{u} n A}
    (h0 : Fintype.card (T.V 0) = 1) (hlast : Fintype.card (T.V (Fin.last n)) = B ^ k)
    (hstep : ∀ t : Fin n, Fintype.card (T.V t.succ) ≤ B * Fintype.card (T.V t.castSucc) ∧
      Fintype.card (T.V t.castSucc) ≤ B * Fintype.card (T.V t.succ)) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ min (B ^ t.1) (B ^ (n + k - t.1)) := by
  refine le_min ?_ ?_
  · induction t using Fin.induction with
    | zero => simpa using h0.le
    | succ s ih =>
      exact (hstep s).1.trans (by rw [Fin.val_succ, pow_succ']; exact Nat.mul_le_mul_left B ih)
  · suffices h : ∀ d (s : Fin (n + 1)),
        n - s.1 = d → Fintype.card (T.V s) ≤ B ^ (n + k - s.1) from
      h (n - t.1) t rfl
    intro d; induction d with
    | zero =>
      intro s _; obtain rfl : s = Fin.last n := Fin.ext (by have := s.2; simp; omega)
      rw [hlast]; simp only [Fin.val_last, Nat.add_sub_cancel_left, le_rfl]
    | succ d ih =>
      intro s _; have hsn : s.1 < n := by omega
      let i : Fin n := ⟨s.1, hsn⟩
      have ihs := ih i.succ (by simp [i]; omega)
      refine (hstep i).2.trans ?_
      rw [show n + k - s.1 = (n + k - i.succ.1) + 1 by simp [i]; omega, pow_succ']
      exact Nat.mul_le_mul_left B ihs

lemma subgroup_minimal_card_E_bounds {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub e))
    (S : Finset Pauli1) (hlab : ∀ w ∈ H, ∀ t : Fin n, w t ∈ S) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card ∧
    Fintype.card (T.V t.castSucc) ≤ (T.E t).card ∧
    (T.E t).card ≤ S.card * Fintype.card (T.V t.castSucc) ∧
    (T.E t).card ≤ S.card * Fintype.card (T.V t.succ) ∧
    (T.E t).card ≤ 2 ^ Module.finrank (ZMod 2) (phaseSubmodule H) := by
  have ⟨hP, hR, hB⟩ := (isMinimalJoint_subgroup_iff_isReduced_isBiproper hsub e).mp hMin
  have h1 := Trellis.isOneToOne_of_card_V_zero_isRightProper hP.1 hB.1
  have hcode : T.code = (H : Set (Fin n → Pauli1)) :=
    hP.code_eq_union.trans (subgroupJointCode_union hsub e)
  have _ : Finite (H : Set (Fin n → Pauli1)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hlabE : ∀ edge ∈ T.E t, edge.2.2 ∈ S := fun edge he ↦ by
    obtain ⟨p, _, _, hpa⟩ := Trellis.Path.throughEdge hR t he
    exact hpa ▸ hlab p.word (show p.word ∈ (H : Set _) from hcode ▸ ⟨p, rfl⟩) t
  exact ⟨card_V_succ_le_card_E_of_isReduced hR t, card_V_castSucc_le_card_E_of_isReduced hR t,
    card_E_le_mul_card_V_castSucc_of_isRightProper hB.1 S hlabE,
    card_E_le_mul_card_V_succ_of_isLeftProper hB.2 S hlabE,
    (card_E_le_natCard_code_of_isOneToOne hR h1 _ hcode t).trans_eq
      (natCard_subgroup_eq_pow_finrank H)⟩

lemma subgroup_minimal_seq_bounds {n m b : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub e))
    (dimH dimH' : ℕ) (hdimH : Module.finrank (ZMod 2) (phaseSubmodule H) = dimH)
    (hdimH' : Module.finrank (ZMod 2) (phaseSubmodule H') = dimH') (hbn : dimH' ≤ b * n)
    (hpstep : ∀ t : Fin n, pastDim H' t.succ ≤ pastDim H' t.castSucc + b)
    (hfstep : ∀ t : Fin n, futDim H t.castSucc ≤ futDim H t.succ + b) :
    let pStar : Fin (n + 1) → ℕ := fun t ↦ b * t.1 - (b * n - dimH')
    let fStar : Fin (n + 1) → ℕ := fun t ↦ dimH - b * t.1
    (∀ t, Fintype.card (T.V t) ≤ 2 ^ (dimH - (pStar t + fStar t))) ∧
    (∀ t : Fin n, (T.E t).card ≤ 2 ^ (dimH - (pStar t.castSucc + fStar t.succ))) ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      2 * (∑ t : Fin n, (2 : ℤ) ^ (dimH - (pStar t.castSucc + fStar t.succ))) -
        ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (pStar t + fStar t)) := by
  obtain ⟨iso⟩ := isMinimalJoint_subgroup_iso_canonical hsub e hMin
  have hV (t : Fin (n + 1)) :
      Fintype.card (T.V t) = 2 ^ (dimH - (pastDim H' t + futDim H t)) := by
    rw [← Fintype.card_congr (iso.vertEquiv t), jointCanonicalTrellis_subgroup_card_V, hdimH]
  have hE (t : Fin n) :
      (T.E t).card = 2 ^ (dimH - (pastDim H' t.castSucc + futDim H t.succ)) := by
    rw [← trellisIso_card_E iso t, jointCanonicalTrellis_subgroup_card_E, hdimH]
  have hmono := seq_complexity_mono (pastDim H') (futDim H) dimH dimH' b
    (by rw [pastDim_last, hdimH']) (by rw [futDim_zero, hdimH]) hbn
    (pastDim_mono H') hpstep hfstep (fun t ↦ hdimH ▸ pastDim_add_futDim_le hsub t)
  refine ⟨fun t ↦ (hV t).symm ▸ hmono.1 t, fun t ↦ (hE t).symm ▸ hmono.2.1 t, ?_⟩
  have hnumV : (T.numVertices : ℤ) =
      ∑ t : Fin (n + 1), (2 : ℤ) ^ (dimH - (pastDim H' t + futDim H t)) := by
    rw [trellis_numVertices_eq, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hV t]; norm_cast
  have hnumE : (T.numEdges : ℤ) =
      ∑ t : Fin n, (2 : ℤ) ^ (dimH - (pastDim H' t.castSucc + futDim H t.succ)) := by
    rw [trellis_numEdges_eq, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hE t]; norm_cast
  rw [hnumV, hnumE]; exact hmono.2.2

/-- Any minimal multi-goal trellis presenting `stabilizerJointCode C` has a unique root
vertex (`|V_0| = 1`) and `2 ^ (2 * k) = 4 ^ k` goal vertices (`|V_n| = 4 ^ k`). -/
theorem stabilizer_minimal_card_endpoints {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    Fintype.card (T.V 0) = 1 ∧ Fintype.card (T.V (Fin.last n)) = 2 ^ (2 * k) ∧
      Fintype.card (T.V (Fin.last n)) = 4 ^ k := by
  obtain ⟨e, _⟩ := hMin.1.2
  have hlast : Fintype.card (T.V (Fin.last n)) = 2 ^ (2 * k) :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  exact ⟨hMin.1.1, hlast, hlast.trans (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul])⟩

/-- Step degree and Wolf edge bounds on any minimal multi-goal trellis presenting
`stabilizerJointCode C`. -/
theorem stabilizer_minimal_card_E_bounds {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C))
    (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card ∧
    Fintype.card (T.V t.castSucc) ≤ (T.E t).card ∧
    (T.E t).card ≤ 4 * Fintype.card (T.V t.castSucc) ∧
    (T.E t).card ≤ 4 * Fintype.card (T.V t.succ) ∧
    (T.E t).card ≤ 2 ^ (n + k) := by
  have hb := subgroup_minimal_card_E_bounds C.S_group_le_N_group (stabilizerQuotientEquiv C)
    hMin Finset.univ (fun _ _ _ ↦ Finset.mem_univ _) t
  rwa [Finset.card_univ, fintype_card_pauli1,
    show phaseSubmodule C.N_group = C.N_eff from phaseSubmodule_pauliSubgroup _,
    C.finrank_N_eff] at hb

/-- Adjacent-layer factor-of-4 bounds on any minimal multi-goal trellis of
`stabilizerJointCode C`. -/
theorem stabilizer_minimal_card_V_step {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C))
    (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ 4 * Fintype.card (T.V t.castSucc) ∧
    Fintype.card (T.V t.castSucc) ≤ 4 * Fintype.card (T.V t.succ) :=
  let hb := stabilizer_minimal_card_E_bounds C hMin t
  ⟨hb.1.trans hb.2.2.1, hb.2.1.trans hb.2.2.2.1⟩

/-- **Layer bound (`eq:bound2`)**: every minimal multi-goal trellis `T` presenting
`stabilizerJointCode C` satisfies `|V_t| ≤ min (4 ^ t) (4 ^ (n + k - t))`. -/
theorem stabilizer_minimal_bound2 {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C))
    (t : Fin (n + 1)) : Fintype.card (T.V t) ≤ min (4 ^ t.1) (4 ^ (n + k - t.1)) :=
  let ⟨h0, _, hlast4⟩ := stabilizer_minimal_card_endpoints C hMin
  minimal_bound_of_step h0 hlast4 (stabilizer_minimal_card_V_step C hMin) t

private lemma stabilizer_minimal_seq_bounds {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    let pStar : Fin (n + 1) → ℕ := fun t ↦ 2 * t.1 - (n + k)
    let fStar : Fin (n + 1) → ℕ := fun t ↦ (n + k) - 2 * t.1
    (∀ t, Fintype.card (T.V t) ≤ 2 ^ (n + k - (pStar t + fStar t))) ∧
    (∀ t : Fin n, (T.E t).card ≤ 2 ^ (n + k - (pStar t.castSucc + fStar t.succ))) ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      2 * (∑ t : Fin n, (2 : ℤ) ^ (n + k - (pStar t.castSucc + fStar t.succ))) -
        ∑ t : Fin (n + 1), (2 : ℤ) ^ (n + k - (pStar t + fStar t)) := by
  have hk := C.hk
  have hs := subgroup_minimal_seq_bounds C.S_group_le_N_group (stabilizerQuotientEquiv C) hMin
    (n + k) (n - k) (by rw [show phaseSubmodule C.N_group = C.N_eff from
      phaseSubmodule_pauliSubgroup _, C.finrank_N_eff]) C.finrank_S_eff (by omega)
    (pastDim_step_le_two C.S_group) (futDim_step_le_two C.N_group)
  rwa [show 2 * n - (n - k) = n + k by omega] at hs

/-- **Theorem (`thm:complexity`, `eq:upV`)**: vertex-count upper bound on any minimal multi-goal
trellis `T` of an `[[n, k]]` stabilizer code (valid for both even and odd `n + k`). -/
theorem stabilizer_minimal_numVertices_le {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    3 * T.numVertices ≤ 5 * 2 ^ (n + k) - 2 ^ (2 * k) - 1 ∧
    (T.numVertices : ℝ) ≤ (5 * (2 : ℝ) ^ (n + k) - (2 : ℝ) ^ (2 * k) - 1) / 3 ∧
    (T.numVertices : ℝ) < (5 / 3 : ℝ) * (2 : ℝ) ^ (n + k) := by
  have hVsum : 3 * T.numVertices ≤
      (if Even (n + k) then 5 else 4) * 2 ^ (n + k) - 2 ^ (2 * k) - 1 :=
    (Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun t _ ↦
      (stabilizer_minimal_seq_bounds C hMin).1 t)).trans_eq (sum_quat_VStar n k C.hk)
  have hp1 : 2 ^ (2 * k) ≤ 2 ^ (n + k) :=
    Nat.pow_le_pow_right (by decide) (by have := C.hk; omega)
  have hp0 : 1 ≤ 2 ^ (n + k) := Nat.one_le_pow _ _ (by decide)
  have hbound : 3 * T.numVertices ≤ 5 * 2 ^ (n + k) - 2 ^ (2 * k) - 1 := by
    refine hVsum.trans ?_; split_ifs <;> omega
  have hr : (3 : ℝ) * T.numVertices ≤ 5 * (2 : ℝ) ^ (n + k) - (2 : ℝ) ^ (2 * k) - 1 := by
    have := Nat.cast_le (α := ℝ).mpr (show 3 * T.numVertices + 2 ^ (2 * k) + 1 ≤ 5 * 2 ^ (n + k)
      from by omega); push_cast at this; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) + 1 := by positivity
  exact ⟨hbound, by linarith, by linarith⟩

/-- **Theorem (`thm:complexity`, `eq:upE`)**: edge-count upper bound on any minimal multi-goal
trellis `T` of an `[[n, k]]` stabilizer code (valid for both even and odd `n + k`). -/
theorem stabilizer_minimal_numEdges_le {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    3 * T.numEdges ≤ 4 * (2 ^ (n + k + 1) - 2 ^ (2 * k) - 1) ∧
    (T.numEdges : ℝ) ≤ 4 * ((2 : ℝ) ^ (n + k + 1) - (2 : ℝ) ^ (2 * k) - 1) / 3 ∧
    (T.numEdges : ℝ) < (8 / 3 : ℝ) * (2 : ℝ) ^ (n + k) := by
  have hEsum : 3 * T.numEdges ≤
      (if Even (n + k) then 8 else 7) * 2 ^ (n + k) - 4 * 2 ^ (2 * k) - 4 :=
    (Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun t _ ↦
      (stabilizer_minimal_seq_bounds C hMin).2.1 t)).trans_eq (sum_quat_EStar n k C.hk)
  have hp1 : 2 ^ (2 * k) ≤ 2 ^ (n + k) :=
    Nat.pow_le_pow_right (by decide) (by have := C.hk; omega)
  have hp0 : 1 ≤ 2 ^ (n + k) := Nat.one_le_pow _ _ (by decide)
  have hbound : 3 * T.numEdges ≤ 4 * (2 ^ (n + k + 1) - 2 ^ (2 * k) - 1) := by
    rw [pow_succ 2 (n + k)]; refine hEsum.trans ?_; split_ifs <;> omega
  have h2k : 2 ^ (2 * k) + 1 ≤ 2 ^ (n + k + 1) := by rw [pow_succ 2 (n + k)]; omega
  have hr : (3 : ℝ) * T.numEdges ≤ 4 * ((2 : ℝ) ^ (n + k + 1) - (2 : ℝ) ^ (2 * k) - 1) := by
    have := Nat.cast_le (α := ℝ).mpr
      (show 3 * T.numEdges + 4 * 2 ^ (2 * k) + 4 ≤ 4 * 2 ^ (n + k + 1) from by omega)
    push_cast at this; linarith
  have hpow : (2 : ℝ) ^ (n + k + 1) = 2 * (2 : ℝ) ^ (n + k) := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) + 1 := by positivity
  exact ⟨hbound, by linarith, by rw [hpow] at hr; linarith⟩

/-- **Theorem (`thm:complexity`, `eq:upcomp`)**: arithmetic complexity upper bound
`2|E| - |V| ≤ (11 * 2 ^ (n + k) - 7 * 2 ^ (2 * k) - 7) / 3 < (11 / 3) * 2 ^ (n + k)`
(valid for both even and odd `n + k`, and holding with the `+ 1` addition-offset included). -/
theorem stabilizer_minimal_complexity_le {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    3 * (2 * (T.numEdges : ℤ) - T.numVertices) ≤
      11 * (2 : ℤ) ^ (n + k) - 7 * (2 : ℤ) ^ (2 * k) - 7 ∧
    2 * (T.numEdges : ℝ) - T.numVertices ≤
      (11 * (2 : ℝ) ^ (n + k) - 7 * (2 : ℝ) ^ (2 * k) - 7) / 3 ∧
    2 * (T.numEdges : ℝ) - T.numVertices < (11 / 3 : ℝ) * (2 : ℝ) ^ (n + k) ∧
    2 * (T.numEdges : ℝ) - T.numVertices + 1 < (11 / 3 : ℝ) * (2 : ℝ) ^ (n + k) := by
  have hk := C.hk
  have h3 := Int.mul_le_mul_of_nonneg_left (stabilizer_minimal_seq_bounds C hMin).2.2
    (by decide : (0 : ℤ) ≤ 3)
  dsimp only at h3; simp only [Fin.val_castSucc, Fin.val_succ] at h3
  rw [mul_sub, ← mul_assoc (3 : ℤ) 2 _, mul_comm (3 : ℤ) 2, mul_assoc (2 : ℤ) 3 _] at h3
  have hp1 : 2 ^ (2 * k) ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 : 1 ≤ 2 ^ (n + k) := Nat.one_le_pow _ _ (by decide)
  have hV := congrArg (Nat.cast (R := ℤ)) (sum_quat_VStar n k C.hk)
  have hE := congrArg (Nat.cast (R := ℤ)) (sum_quat_EStar n k C.hk)
  have hboundZ : 3 * (2 * (T.numEdges : ℤ) - T.numVertices) ≤
      11 * (2 : ℤ) ^ (n + k) - 7 * (2 : ℤ) ^ (2 * k) - 7 := by
    split_ifs at hV hE <;> rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hV hE <;>
      push_cast at hV hE
    · linarith
    · have : (0 : ℤ) ≤ (2 : ℤ) ^ (n + k) := by positivity
      linarith
  have hrealZ : (3 : ℝ) * (2 * (T.numEdges : ℝ) - T.numVertices) ≤
      11 * (2 : ℝ) ^ (n + k) - 7 * (2 : ℝ) ^ (2 * k) - 7 := by
    have := Int.cast_le (R := ℝ).mpr hboundZ; push_cast at this; linarith
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast Nat.one_le_pow (2 * k) 2 (by decide)
  exact ⟨hboundZ, by linarith, by linarith, by linarith⟩

lemma two_numEdges_sub_numVertices_ge_of_reduced {n : ℕ} {A : Fin n → Type*}
    {T : Trellis.{u} n A} (h0 : Fintype.card (T.V 0) = 1)
    (hE : ∀ t : Fin n, Fintype.card (T.V t.succ) ≤ (T.E t).card)
    (hne : ∀ t : Fin (n + 1), 1 ≤ Fintype.card (T.V t)) :
    (n : ℤ) - 1 ≤ 2 * (T.numEdges : ℤ) - T.numVertices := by
  have hreord : 2 * (T.numEdges : ℤ) - T.numVertices =
      (∑ t : Fin n, (2 * ((T.E t).card : ℤ) - Fintype.card (T.V t.succ))) -
        Fintype.card (T.V 0) := by
    rw [trellis_numVertices_eq, trellis_numEdges_eq, Fin.sum_univ_succ, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [hreord, h0]
  calc (n : ℤ) - 1 = (∑ _ : Fin n, (1 : ℤ)) - 1 := by simp
    _ ≤ (∑ t : Fin n, (2 * ((T.E t).card : ℤ) - Fintype.card (T.V t.succ))) - 1 :=
        sub_le_sub_right
          (Finset.sum_le_sum fun t _ ↦ by have := hE t; have := hne t.succ; omega) 1

lemma nonempty_verts_of_subgroup {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hP : T.PresentsJointCode (subgroupJointCode hsub e))
    (t : Fin (n + 1)) : 1 ≤ Fintype.card (T.V t) := by
  let i₀ := e.symm (QuotientGroup.mk 1)
  obtain ⟨w, hw⟩ := subgroupJointCode_nonempty hsub e i₀
  obtain ⟨p, _⟩ := hP.code_eq_union ▸
    (show w ∈ (subgroupJointCode hsub e).union from (JointCode.mem_union _).mpr ⟨i₀, hw⟩)
  exact Fintype.card_pos_iff.mpr ⟨p.verts t⟩

/-- For `1 ≤ n`, any minimal multi-goal trellis of `stabilizerJointCode C` satisfies
`T.numVertices < 2 * T.numEdges`, so `2 * |E| - |V| > 0`. -/
theorem stabilizer_minimal_complexity_pos {n k : ℕ} (hn : 1 ≤ n) (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    T.numVertices < 2 * T.numEdges ∧ 0 < 2 * (T.numEdges : ℝ) - T.numVertices := by
  have ⟨h0, hlast, _⟩ := stabilizer_minimal_card_endpoints C hMin
  have hE := stabilizer_minimal_card_E_bounds C hMin
  have hne := nonempty_verts_of_subgroup C.S_group_le_N_group (stabilizerQuotientEquiv C) hMin.1
  have hsum : (T.numVertices : ℤ) < 2 * (T.numEdges : ℤ) := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · rw [← sub_pos, trellis_numVertices_eq, trellis_numEdges_eq, Fin.sum_univ_two,
        Fin.sum_univ_one, h0, show (1 : Fin 2) = Fin.last 1 from rfl, hlast]
      obtain ⟨iso⟩ := isMinimalJoint_subgroup_iso_canonical C.S_group_le_N_group
        (stabilizerQuotientEquiv C) hMin
      have hE0 : (T.E 0).card = 2 ^ (1 + k) := by
        rw [← trellisIso_card_E iso 0, jointCanonicalTrellis_subgroup_card_E,
          show Fin.castSucc (0 : Fin 1) = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
          pastDim_zero, futDim_last, add_zero, tsub_zero,
          show Module.finrank (ZMod 2) (phaseSubmodule C.N_group) = 1 + k by
            rw [show phaseSubmodule C.N_group = C.N_eff from phaseSubmodule_pauliSubgroup _,
              C.finrank_N_eff]]
      rw [hE0]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp C.hk with rfl | rfl <;> decide
    · have := two_numEdges_sub_numVertices_ge_of_reduced h0 (fun t ↦ (hE t).1) hne; omega
  exact ⟨Int.ofNat_lt.mp hsum, by exact_mod_cast Int.sub_pos.mpr hsum⟩

/-- **Over-`3n/11` improvement bound**: for `1 ≤ n`, using a minimal multi-goal trellis reduces
decoding complexity compared to exhaustive search `n * 2 ^ (n + k)` by a factor strictly
exceeding `3 * n / 11`. -/
theorem stabilizer_minimal_improvement_gt {n k : ℕ} (hn : 1 ≤ n) (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (stabilizerJointCode C)) :
    3 * (n : ℝ) / 11 <
      ((n : ℝ) * (2 : ℝ) ^ (n + k)) / (2 * (T.numEdges : ℝ) - T.numVertices) ∧
    3 * (n : ℝ) / 11 <
      ((n : ℝ) * (2 : ℝ) ^ (n + k)) / (2 * (T.numEdges : ℝ) - T.numVertices + 1) := by
  have hpos := (stabilizer_minimal_complexity_pos hn C hMin).2
  have ⟨_, _, hlt1, hlt2⟩ := stabilizer_minimal_complexity_le C hMin
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + k) := by positivity
  refine ⟨(lt_div_iff₀ hpos).mpr ?_, (lt_div_iff₀ (by linarith)).mpr ?_⟩
  · have := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 3 * (n : ℝ) / 11); linarith
  · have := mul_lt_mul_of_pos_left hlt2 (by positivity : 0 < 3 * (n : ℝ) / 11); linarith

end StabilizerComplexity

end Papers.arxiv_2410_07897
end
