module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.ConnectedCriteria
public import Papers.arxiv_2411_07652.DisconnectedCriteria

/-!
# Finite Counterexample for Disconnected Fixed Per-Subgroup Relabeling

This module provides an explicit finite counterexample for Section 4 Case 1 (Corollary 4.25,
`main.tex:1094–1096`) of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under
standard Lean axioms:

* `cor_4_25_fixed_relabeling_counterexample` on `Multiplicative (ZMod 9 × ZMod 3)`:
  certifies that fixing a single pointed `K`-to-`H` Haar relabeling `ω_K` per subgroup `K ≠ H`
  fails to reach every isomorphic Haar graph `haarGraph A T` even when `T_H = {1}` is an
  ABCI-extension for `haarGraph H (Subtype.val ⁻¹' S)` and `haarIsoSet A` is included on the left.

## Main declarations

* `Papers.«arxiv-2411.07652».cor_4_25_fixed_relabeling_counterexample`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Corollary 4.25 (`\label{disconnected final}`, L1094–1096 & L1114–1117):
    `cor_4_25_fixed_relabeling_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

section DisconnectedCounterexamples

private def z9z3RelabToFun (k : ZMod 9 × ZMod 3) : ZMod 9 × ZMod 3 :=
  (((k.2.val + 3 * (k.1.val / 3) : ℕ) : ZMod 9), 0)

private def z9z3RelabInvFun (h : ZMod 9 × ZMod 3) : ZMod 9 × ZMod 3 :=
  (((3 * (h.1.val / 3) : ℕ) : ZMod 9), ((h.1.val % 3 : ℕ) : ZMod 3))

private def z9z3SwapToFun (x : ZMod 9 × ZMod 3) : ZMod 9 × ZMod 3 :=
  (((x.2.val + 3 * (x.1.val % 3) : ℕ) : ZMod 9), ((x.1.val / 3 : ℕ) : ZMod 3))

private def z9z3SwapInvFun (y : ZMod 9 × ZMod 3) : ZMod 9 × ZMod 3 :=
  (((y.1.val / 3 + 3 * y.2.val : ℕ) : ZMod 9), ((y.1.val % 3 : ℕ) : ZMod 3))

private lemma z9z3_relab_left_inv :
    ∀ x : ZMod 9 × ZMod 3, 3 * x.1 = 0 → z9z3RelabInvFun (z9z3RelabToFun x) = x := by
  decide

private lemma z9z3_relab_right_inv :
    ∀ x : ZMod 9 × ZMod 3, x.2 = 0 → z9z3RelabToFun (z9z3RelabInvFun x) = x := by
  decide

private lemma z9z3_relab_adj_iff :
    ∀ x y : ZMod 9 × ZMod 3, 3 * x.1 = 0 → 3 * y.1 = 0 →
      ((3 * (-z9z3RelabToFun x + z9z3RelabToFun y).1 ≠ 0 ∧
        (-z9z3RelabToFun x + z9z3RelabToFun y).2 = 0) ↔ (-x + y).2 ≠ 0) := by
  decide

private lemma z9z3_swap_left_inv :
    ∀ x : ZMod 9 × ZMod 3, z9z3SwapInvFun (z9z3SwapToFun x) = x := by decide

private lemma z9z3_swap_right_inv :
    ∀ y : ZMod 9 × ZMod 3, z9z3SwapToFun (z9z3SwapInvFun y) = y := by decide

private lemma z9z3_swap_adj_iff :
    ∀ x y : ZMod 9 × ZMod 3,
      (3 * (-z9z3SwapToFun x + z9z3SwapToFun y).1 = 0 ∧
        (-z9z3SwapToFun x + z9z3SwapToFun y).1 ≠ 0) ↔
      (3 * (-x + y).1 ≠ 0 ∧ (-x + y).2 = 0) := by
  decide

private lemma z9z3_twin_T_check :
    ∀ b₁ : ZMod 9, ∀ _b₂ : ZMod 3,
      (∀ a₁ : ZMod 9, ∀ _a₂ : ZMod 3,
        (3 * (a₁ + b₁) = 0 ∧ (a₁ + b₁) ≠ 0) ↔ (3 * a₁ = 0 ∧ a₁ ≠ 0)) ↔ b₁ = 0 := by
  decide

private lemma z9z3_three_mul_zmod3_val :
    ∀ a : ZMod 3, 3 * ((3 * a.val : ℕ) : ZMod 9) = 0 := by
  decide

private lemma z3_three_nsmul :
    ∀ y : ZMod 3, (3 : ℕ) • y = 0 := by decide

private lemma z9z3_three_mul_div3 :
    ∀ z : ZMod 9, 3 * z = 0 →
      ((3 * (((z.val / 3 : ℕ) : ZMod 3).val) : ℕ) : ZMod 9) = z := by
  decide

private lemma z9z3_zmod3_mul3_div3 :
    ∀ r : ZMod 3, ((((3 * r.val : ℕ) : ZMod 9).val / 3 : ℕ) : ZMod 3) = r := by
  decide

private lemma reachable_map_iso_iff_cx {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (Φ : Γ₁ ≃g Γ₂) (x y : V₁) :
    Γ₂.Reachable (Φ x) (Φ y) ↔ Γ₁.Reachable x y := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨w.map Φ.toHom⟩⟩
  have hw := w.map Φ.symm.toHom
  change Γ₁.Walk (Φ.symm (Φ x)) (Φ.symm (Φ y)) at hw
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at hw
  exact ⟨hw⟩

private lemma isABCIGraph_compl_singleton {D : Type*} [Group D] [Finite D] (hD : 2 ≤ Nat.card D) :
    IsABCIGraph D ({q : D | q ≠ 1} : Set D) := by
  classical
  let U : Set D := {q : D | q ≠ 1}
  have hex_ne : ∃ d : D, d ≠ 1 := by
    by_contra hall; push Not at hall
    have hsub : Subsingleton D := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    have hle : Nat.card D ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hcard_ne (q : D) : Nat.card ({r : D | r ≠ q} : Set D) + 1 = Nat.card D := by
    let _ := Fintype.ofFinite D
    have hsplit : insert q ({r : D | r ≠ q} : Set D) = Set.univ := by ext r; simp [eq_or_ne]
    have hq : q ∉ ({r : D | r ≠ q} : Set D) := fun h ↦ h rfl
    have hnc := Set.ncard_insert_of_notMem hq (Set.toFinite _)
    rw [hsplit, Set.ncard_univ, ← Nat.card_coe_set_eq] at hnc; exact hnc.symm
  intro V; refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ _⟩⟩
  have hdegU (p : ZMod 2 × D) : Nat.card ((haarGraph D U).neighborSet p) =
      Nat.card ({r : D | r ≠ p.2} : Set D) := by
    rcases p with ⟨i, q⟩
    refine Nat.card_congr
      { toFun := fun ⟨⟨_, r⟩, hr⟩ ↦ ⟨r, fun hrq ↦ by
          subst hrq; rw [SimpleGraph.mem_neighborSet] at hr
          rcases hr with ⟨_, _, hmem⟩ | ⟨_, _, hmem⟩ <;> simp [U] at hmem⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨(i + 1, r), by
          rw [SimpleGraph.mem_neighborSet]; rcases zmodTwo_cases i with rfl | rfl
          · exact Or.inl ⟨rfl, rfl, by simpa [U, inv_mul_eq_one] using hr.symm⟩
          · exact Or.inr ⟨rfl, rfl, by simpa [U, inv_mul_eq_one] using hr⟩⟩
        left_inv := fun ⟨⟨j, r⟩, hr⟩ ↦ Subtype.ext (Prod.ext (by
          rw [SimpleGraph.mem_neighborSet] at hr
          rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
          · exact False.elim (haarGraph_not_adj_same _ 0 _ _ hr)
          · rfl
          · exact (by decide : (1 : ZMod 2) + 1 = 0)
          · exact False.elim (haarGraph_not_adj_same _ 1 _ _ hr)) rfl)
        right_inv := fun _ ↦ rfl }
  have hdegV : Nat.card V + 1 = Nat.card D := by
    have hbij : (haarGraph D V).neighborSet (0, 1) ≃ V :=
      { toFun := fun ⟨⟨_, r⟩, hr⟩ ↦ ⟨r, by
          rw [SimpleGraph.mem_neighborSet] at hr
          rcases hr with ⟨_, _, hmem⟩ | ⟨h01, _, _⟩
          · simpa using hmem
          · exact False.elim (zero_ne_one h01)⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨(1, r), by
          rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one]; simpa using hr⟩
        left_inv := fun ⟨⟨_, _⟩, hr⟩ ↦ Subtype.ext (Prod.ext (by
          rw [SimpleGraph.mem_neighborSet] at hr
          rcases hr with ⟨_, h1, _⟩ | ⟨h01, _, _⟩
          · exact h1.symm
          · exact False.elim (zero_ne_one h01)) rfl)
        right_inv := fun _ ↦ rfl }
    have hnb : (haarGraph D U).neighborSet (Φ.symm (0, 1)) ≃
        (haarGraph D V).neighborSet (0, 1) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨Φ w, by
          rw [SimpleGraph.mem_neighborSet] at hw ⊢
          have := Φ.map_rel_iff.mpr hw; rwa [Φ.apply_symm_apply] at this⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨Φ.symm w, by
          rw [SimpleGraph.mem_neighborSet] at hw ⊢; exact Φ.symm.map_rel_iff.mpr hw⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Φ.symm_apply_apply w)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Φ.apply_symm_apply w) }
    rw [← Nat.card_congr hbij, ← Nat.card_congr hnb, hdegU, hcard_ne]
  have hex_miss : ∃ d : D, d ∉ V := by
    by_contra hall; push Not at hall
    have hVuniv : V = Set.univ := Set.eq_univ_of_forall hall
    rw [hVuniv, Nat.card_coe_set_eq, Set.ncard_univ] at hdegV; omega
  obtain ⟨d, hd⟩ := hex_miss
  have hV_eq : V = {q : D | q ≠ d} :=
    Set.eq_of_subset_of_ncard_le (fun q hq hqd ↦ hd (hqd ▸ hq))
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; have := hcard_ne d; omega)
      (Set.toFinite _)
  refine ⟨haarRightUpper d⁻¹, ⟨0, 1, d⁻¹, by simp⟩, ?_⟩
  rw [permMapGraph_haarRightUpper, inv_inv, haarGraph_eq_iff, hV_eq]
  ext q; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hqd ↦ ⟨q * d⁻¹, fun h ↦ hqd (eq_of_mul_inv_eq_one h), d, rfl, by simp⟩⟩
  rintro ⟨x, hx, y, hy, hxy⟩ hqd; rw [hy, hqd] at hxy
  exact hx (mul_right_cancel (hxy.trans (one_mul d).symm))

/-- Finite counterexample on `A = Multiplicative (ZMod 9 × ZMod 3)` showing that fixing a single
`K`-to-`H` Haar relabeling `ω_K` per subgroup `K ≠ H` fails to reach every isomorphic Haar graph
`haarGraph A T` even when `T_H = {1}` is an ABCI-extension (`haarGraph H (Subtype.val ⁻¹' S)` is
an ABCI-graph) and `haarIsoSet A` is included on the left: for `W_K = {(3x, y) | y ≠ 0}` and
`T = {(3x, y) | x ≠ 0}`, `ω_K` satisfies `IsSubgroupHaarRelabeling K H W_K (Subtype.val ⁻¹' S) ω_K`,
`haarGraph A S ≃g haarGraph A T`, yet no map
`ψ_A * haarRightUpper b * (liftCosetComponentEquiv α_Q ω_K)⁻¹ * liftComponentPermToHaar H ψ_H`
maps `haarGraph A S` to `haarGraph A T`. -/
theorem cor_4_25_fixed_relabeling_counterexample :
    let A := Multiplicative (ZMod 9 × ZMod 3)
    let H : Subgroup A :=
      { carrier := {x : A | (Multiplicative.toAdd x).2 = 0}
        one_mem' := rfl
        mul_mem' := fun {x y} hx hy ↦ by
          change (Multiplicative.toAdd x + Multiplicative.toAdd y).2 = 0
          have hx0 : (Multiplicative.toAdd x).2 = 0 := hx
          have hy0 : (Multiplicative.toAdd y).2 = 0 := hy
          simp [hx0, hy0]
        inv_mem' := fun {x} hx ↦ by
          change (-Multiplicative.toAdd x).2 = 0
          have hx0 : (Multiplicative.toAdd x).2 = 0 := hx
          simp [hx0] }
    let K : Subgroup A :=
      { carrier := {x : A | 3 * (Multiplicative.toAdd x).1 = 0}
        one_mem' := by change 3 * (0 : ZMod 9) = 0; simp
        mul_mem' := fun {x y} hx hy ↦ by
          change 3 * (Multiplicative.toAdd x + Multiplicative.toAdd y).1 = 0
          have hx0 : 3 * (Multiplicative.toAdd x).1 = 0 := hx
          have hy0 : 3 * (Multiplicative.toAdd y).1 = 0 := hy
          rw [Prod.fst_add, mul_add, hx0, hy0, add_zero]
        inv_mem' := fun {x} hx ↦ by
          change 3 * (-Multiplicative.toAdd x).1 = 0
          have hx0 : 3 * (Multiplicative.toAdd x).1 = 0 := hx
          rw [Prod.fst_neg, mul_neg, hx0, neg_zero] }
    let S : Set A := {x : A | 3 * (Multiplicative.toAdd x).1 ≠ 0 ∧ (Multiplicative.toAdd x).2 = 0}
    let W_K : Set K := {k : K | (Multiplicative.toAdd k.1).2 ≠ 0}
    let T : Set A := {x : A | 3 * (Multiplicative.toAdd x).1 = 0 ∧ (Multiplicative.toAdd x).1 ≠ 0}
    S.Nonempty ∧ ¬ (haarGraph A S).Connected ∧
      (haarGraph A S).Reachable (0, 1) (1, (1 : A)⁻¹) ∧
      H = Subgroup.closure ((S * {1}) * (S * {1})⁻¹) ∧
      IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {1})) {1} ∧
      K ≠ H ∧ Nat.card K = Nat.card H ∧
      Nonempty (haarGraph A S ≃g haarGraph A T) ∧
      ∃ ω_K : ZMod 2 × K ≃ ZMod 2 × H,
        IsSubgroupHaarRelabeling K H W_K (Subtype.val ⁻¹' (S * {1})) ω_K ∧
        ¬ ∃ (ψ_A : Equiv.Perm (ZMod 2 × A)) (b : A) (α_Q : (A ⧸ K) ≃ (A ⧸ H))
            (ψ_H : Equiv.Perm (ZMod 2 × H)),
          ψ_A ∈ haarIsoSet A ∧ α_Q ((1 : A) : A ⧸ K) = ((1 : A) : A ⧸ H) ∧
          ψ_H ∈ haarIsoSet H ∧ ψ_H (0, 1) = (0, 1) ∧
          permMapGraph
            (ψ_A * haarRightUpper b * (liftCosetComponentEquiv α_Q ω_K)⁻¹ *
              liftComponentPermToHaar H ψ_H * (haarRightUpper (1 : A))⁻¹)
            (haarGraph A S) = haarGraph A T := by
  intro A H K S W_K T
  let s₁ : A := Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))
  let s₂ : A := Multiplicative.ofAdd ((2 : ZMod 9), (0 : ZMod 3))
  let s₈ : A := Multiplicative.ofAdd ((8 : ZMod 9), (0 : ZMod 3))
  have hs₁_mem : s₁ ∈ S := ⟨by decide, rfl⟩
  have hs₂_mem : s₂ ∈ S := ⟨by decide, rfl⟩
  have hs₈_mem : s₈ ∈ S := ⟨by decide, rfl⟩
  have hS_ne : S.Nonempty := ⟨s₁, hs₁_mem⟩
  have hSH : S ⊆ (H : Set A) := fun _ hx ↦ hx.2
  have hS_mul1 : S * {(1 : A)} = S := by ext x; simp
  have hH_lt : H < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hm : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)) ∈ H := by rw [htop]; trivial
    exact (by decide : (1 : ZMod 3) ≠ 0) hm
  have hdisc : ¬ (haarGraph A S).Connected := by
    intro hconn
    have ⟨g, hg⟩ : ∃ g : A, g ∉ H := by
      by_contra hall; push Not at hall
      exact hH_lt.ne (Subgroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
    let isoW := pointedHaarGraphSubsetIsoWreath hSH
    obtain ⟨w⟩ := hconn.preconnected (0, 1) (0, g)
    have hr := (reachable_map_iso_iff_cx isoW (0, 1) (0, g)).mpr ⟨w⟩
    change ((⊥ : SimpleGraph (A ⧸ H)).lexProd (haarGraph H (Subtype.val ⁻¹' S))).Reachable
      (pointedHaarComponentEquiv H (0, 1)) (pointedHaarComponentEquiv H (0, g)) at hr
    rw [pointedHaarComponentEquiv_one, lexProd_bot_left_reachable_iff,
      pointedHaarComponentEquiv_fst, QuotientGroup.eq, inv_one, one_mul] at hr
    exact hg hr.1
  have ha_reach : (haarGraph A S).Reachable (0, 1) (1, (1 : A)⁻¹) := by
    have e1 : (haarGraph A S).Adj (0, 1) (1, s₁) := by
      rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact hs₁_mem
    have e2 : (haarGraph A S).Adj (1, s₁) (0, s₈) := by
      rw [haarGraph_adj_one_zero]
      have heq : s₈⁻¹ * s₁ = s₂ := Multiplicative.toAdd.injective (by decide)
      exact heq ▸ hs₂_mem
    have e3 : (haarGraph A S).Adj (0, s₈) (1, (1 : A)⁻¹) := by
      rw [haarGraph_adj_zero_one, inv_one]
      have heq : s₈⁻¹ * 1 = s₁ := Multiplicative.toAdd.injective (by decide)
      exact heq ▸ hs₁_mem
    exact e1.reachable.trans (e2.reachable.trans e3.reachable)
  have hcl_eq : H = Subgroup.closure ((S * {1}) * (S * {1})⁻¹) := by
    rw [hS_mul1]; apply le_antisymm
    · intro h hh
      have hs1_in : s₁ ∈ Subgroup.closure (S * S⁻¹) := by
        have heq : s₂ * s₁⁻¹ = s₁ := Multiplicative.toAdd.injective (by decide)
        exact heq ▸ Subgroup.subset_closure ⟨s₂, hs₂_mem, s₁⁻¹, Set.inv_mem_inv.mpr hs₁_mem, rfl⟩
      have hpow : s₁ ^ (Multiplicative.toAdd h).1.val = h := by
        apply Multiplicative.toAdd.injective
        change (Multiplicative.toAdd h).1.val • ((1 : ZMod 9), (0 : ZMod 3)) =
          Multiplicative.toAdd h
        have hh2 : (Multiplicative.toAdd h).2 = 0 := hh
        ext <;> simp [hh2]
      exact hpow ▸ pow_mem hs1_in _
    · rw [Subgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact H.mul_mem (hSH hu) (H.inv_mem_iff.mp (hSH (Set.mem_inv.mp hv)))
  have hK_ne_H : K ≠ H := fun heq ↦ by
    have hm : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)) ∈ K := by
      change 3 * (0 : ZMod 9) = 0; simp
    rw [heq] at hm; exact (by decide : (1 : ZMod 3) ≠ 0) hm
  let eKH_type : K ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun k ↦
        (((Multiplicative.toAdd k.1).1.val / 3 : ℕ), (Multiplicative.toAdd k.1).2)
      invFun := fun p ↦ ⟨Multiplicative.ofAdd (((3 * p.1.val : ℕ) : ZMod 9), p.2), by
        change 3 * ((3 * p.1.val : ℕ) : ZMod 9) = 0
        rcases p with ⟨a, _⟩; exact z9z3_three_mul_zmod3_val a⟩
      left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
        rcases hka : Multiplicative.toAdd k with ⟨k1, k2⟩
        have hk1 : 3 * k1 = 0 := by
          change 3 * (Multiplicative.toAdd k).1 = 0 at hk
          rw [hka] at hk; exact hk
        dsimp only; rw [hka]
        exact Prod.ext (z9z3_three_mul_div3 k1 hk1) rfl))
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by dsimp only; exact z9z3_zmod3_mul3_div3 a) rfl }
  let eH_Z9 : H ≃* Multiplicative (ZMod 9) :=
    { toFun := fun h ↦ Multiplicative.ofAdd (Multiplicative.toAdd h.1).1
      invFun := fun z ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd z, 0), rfl⟩
      left_inv := fun ⟨h, hh⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective
        (Prod.ext rfl (hh : (Multiplicative.toAdd h).2 = 0).symm))
      right_inv := fun z ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcard_K : Nat.card K = 9 := by
    rw [Nat.card_congr eKH_type, Nat.card_prod, Nat.card_zmod]
  have hcard_H : Nat.card H = 9 := by
    rw [Nat.card_congr eH_Z9.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard_KH : Nat.card K = Nat.card H := hcard_K.trans hcard_H.symm
  have hABCI_H : IsABCIGraph H (Subtype.val ⁻¹' (S * {1})) := by
    rw [hS_mul1]
    let S_H : Set H := Subtype.val ⁻¹' S
    have hS_H_iff (z : H) : z ∈ S_H ↔ 3 * (Multiplicative.toAdd z.1).1 ≠ 0 :=
      ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, z.2⟩⟩
    have hS_H_ne : S_H.Nonempty := ⟨⟨s₁, hSH hs₁_mem⟩, hs₁_mem⟩
    have hcycH : IsCyclic H :=
      ⟨eH_Z9.symm (Multiplicative.ofAdd 1), fun x ↦ ⟨(eH_Z9 x).toAdd.val, by
        apply eH_Z9.injective; dsimp only; rw [zpow_natCast, map_pow, eH_Z9.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        change (Multiplicative.toAdd x.1).1.val • (1 : ZMod 9) = (Multiplicative.toAdd x.1).1
        simp⟩⟩
    have hSylowH : IsElementaryAbelianOrCyclicSylow H :=
      isElementaryAbelianOrCyclicSylow_of_isCyclic
    let C := cayleyTwinSubgroup H S_H
    have hC_iff (h : H) : h ∈ C ↔ 3 * (Multiplicative.toAdd h.1).1 = 0 := by
      rw [mem_cayleyTwinSubgroup_iff]
      constructor
      · intro hh
        have h0 := hh (1 : H)
        rw [one_mul, hS_H_iff, hS_H_iff] at h0
        by_contra hne
        exact h0.mp hne (by change 3 * (0 : ZMod 9) = 0; simp)
      · intro hh y
        rw [hS_H_iff, hS_H_iff]
        change 3 * ((Multiplicative.toAdd y.1).1 + (Multiplicative.toAdd h.1).1) ≠ 0 ↔
          3 * (Multiplicative.toAdd y.1).1 ≠ 0
        rw [mul_add, hh, add_zero]
    have hU_eq : QuotientGroup.mk' C '' S_H = {q : H ⧸ C | q ≠ 1} := by
      ext q; obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective C q
      simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      refine ⟨?_, fun hne ↦ ⟨h, ⟨fun h3 ↦ hne ((hC_iff h).mpr h3), h.2⟩, rfl⟩⟩
      rintro ⟨k, hk, hkh⟩ h3
      have hdiff : k⁻¹ * h ∈ C := QuotientGroup.eq.mp hkh
      rw [hC_iff] at hdiff h3
      have hsub : 3 * (-(Multiplicative.toAdd k.1).1 + (Multiplicative.toAdd h.1).1) = 0 := hdiff
      rw [mul_add, mul_neg, h3, add_zero, neg_eq_zero] at hsub
      exact hk.1 hsub
    have hcardC : Nat.card C = 3 := by
      let e3 : C ≃ ZMod 3 :=
        { toFun := fun c ↦ ((Multiplicative.toAdd c.1.1).1.val / 3 : ℕ)
          invFun := fun r ↦ ⟨eH_Z9.symm (Multiplicative.ofAdd ((3 * r.val : ℕ) : ZMod 9)), by
            rw [hC_iff]; dsimp only [eH_Z9]; fin_cases r <;> decide⟩
          left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (Subtype.ext (Multiplicative.toAdd.injective (by
            have hc3 : 3 * (Multiplicative.toAdd c.1).1 = 0 := (hC_iff c).mp hc
            have hc2 : (Multiplicative.toAdd c.1).2 = 0 := c.2
            exact Prod.ext (z9z3_three_mul_div3 _ hc3) hc2.symm)))
          right_inv := fun r ↦ by dsimp only [eH_Z9]; exact z9z3_zmod3_mul3_div3 r }
      rw [Nat.card_congr e3, Nat.card_zmod]
    have hcardQ : 2 ≤ Nat.card (H ⧸ C) := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      rw [hcard_H, hcardC] at hm; omega
    exact case2_sylow_isABCIGraph_of_quotient hSylowH hS_H_ne
      (hU_eq ▸ isABCIGraph_compl_singleton hcardQ)
  have hExt_H : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {1})) {1} := by
    have hSol : IsHaarGraphSolvingSet H (Subtype.val ⁻¹' (S * {1})) (haarIsoSet H * {1}) := by
      simpa [isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet] using hABCI_H
    exact (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph H _
      (Set.mem_singleton 1) (by rintro _ rfl; rfl)).mp hSol
  have hiso_ST : Nonempty (haarGraph A S ≃g haarGraph A T) := by
    let sw : A ≃ A :=
      { toFun := fun x ↦ Multiplicative.ofAdd (z9z3SwapToFun (Multiplicative.toAdd x))
        invFun := fun y ↦ Multiplicative.ofAdd (z9z3SwapInvFun (Multiplicative.toAdd y))
        left_inv := fun x ↦ Multiplicative.toAdd.injective (z9z3_swap_left_inv _)
        right_inv := fun y ↦ Multiplicative.toAdd.injective (z9z3_swap_right_inv _) }
    refine ⟨{ toEquiv := Equiv.prodCongr (Equiv.refl (ZMod 2)) sw, map_rel_iff' := fun {p q} ↦ ?_ }⟩
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
    · change (haarGraph A T).Adj (0, sw x) (1, sw y) ↔ (haarGraph A S).Adj (0, x) (1, y)
      rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one]
      exact z9z3_swap_adj_iff (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    · change (haarGraph A T).Adj (1, sw x) (0, sw y) ↔ (haarGraph A S).Adj (1, x) (0, y)
      rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero]
      exact z9z3_swap_adj_iff (Multiplicative.toAdd y) (Multiplicative.toAdd x)
    · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)
  let fKH : K ≃ H :=
    { toFun := fun k ↦ ⟨Multiplicative.ofAdd (z9z3RelabToFun (Multiplicative.toAdd k.1)), rfl⟩
      invFun := fun h ↦ ⟨Multiplicative.ofAdd (z9z3RelabInvFun (Multiplicative.toAdd h.1)), by
        have hh2 : (Multiplicative.toAdd h.1).2 = 0 := h.2
        change 3 * ((3 * ((Multiplicative.toAdd h.1).1.val / 3 : ℕ) : ℕ) : ZMod 9) = 0
        have : ∀ z : ZMod 9, 3 * ((3 * (z.val / 3 : ℕ) : ℕ) : ZMod 9) = 0 := by decide
        exact this _⟩
      left_inv := fun k ↦ Subtype.ext (Multiplicative.toAdd.injective
        (z9z3_relab_left_inv _ k.2))
      right_inv := fun h ↦ Subtype.ext (Multiplicative.toAdd.injective
        (z9z3_relab_right_inv _ h.2)) }
  let ω_K : ZMod 2 × K ≃ ZMod 2 × H := Equiv.prodCongr (Equiv.refl (ZMod 2)) fKH
  have hfKH_one : fKH 1 = 1 := Subtype.ext (Multiplicative.toAdd.injective (by decide))
  let hω_iso : haarGraph K W_K ≃g haarGraph H (Subtype.val ⁻¹' (S * {1})) :=
    { toEquiv := ω_K
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
        rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
        · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
        · change (haarGraph H (Subtype.val ⁻¹' (S * {1}))).Adj (0, fKH x) (1, fKH y) ↔
            (haarGraph K W_K).Adj (0, x) (1, y)
          rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, hS_mul1]
          exact z9z3_relab_adj_iff (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1) x.2 y.2
        · change (haarGraph H (Subtype.val ⁻¹' (S * {1}))).Adj (1, fKH x) (0, fKH y) ↔
            (haarGraph K W_K).Adj (1, x) (0, y)
          rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, hS_mul1]
          exact z9z3_relab_adj_iff (Multiplicative.toAdd y.1) (Multiplicative.toAdd x.1) y.2 x.2
        · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _) }
  have hω_rel : IsSubgroupHaarRelabeling K H W_K (Subtype.val ⁻¹' (S * {1})) ω_K :=
    ⟨Prod.ext rfl hfKH_one, fun _ ↦ rfl, hω_iso, rfl⟩
  refine ⟨hS_ne, hdisc, ha_reach, hcl_eq, hExt_H, hK_ne_H, hcard_KH, hiso_ST, ω_K, hω_rel, ?_⟩
  rintro ⟨ψ_A, b, α_Q, ψ_H, hψA, hα1, hψH, hψH1, hmap⟩
  let c₀ : A := Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))
  have hc₀_H : c₀ ∈ H := rfl
  have hc₀_K : c₀ ∈ K := by change 3 * (3 : ZMod 9) = 0; decide
  have hc₀_ne : c₀ ≠ 1 := fun h ↦ (by decide : (3 : ZMod 9) ≠ 0)
    (congrArg (fun x : A ↦ (Multiplicative.toAdd x).1) h)
  have hfKH_c₀ : fKH ⟨c₀, hc₀_K⟩ = ⟨c₀, hc₀_H⟩ := by
    apply Subtype.ext; apply Multiplicative.toAdd.injective
    change z9z3RelabToFun ((3 : ZMod 9), (0 : ZMod 3)) = (3, 0); decide
  have hωK_c₀ : ω_K (0, ⟨c₀, hc₀_K⟩) = (0, ⟨c₀, hc₀_H⟩) := Prod.ext rfl hfKH_c₀
  rcases hψH with ⟨iH, βH, h₀, rfl⟩
  rcases zmodTwo_cases iH with rfl | rfl
  · simp only [↓reduceIte, one_mul] at hmap hψH1
    let V_H : Set H := βH '' ((Subtype.val ⁻¹' S) * {h₀⁻¹})
    have hlift_H :
        permMapGraph (liftComponentPermToHaar H (haarLiftAutHom H βH * haarRightUpper h₀))
          (haarGraph A S) = haarGraph A (Subtype.val '' V_H) := by
      have hV_sub : (Subtype.val '' V_H : Set A) ⊆ (H : Set A) := by
        rintro _ ⟨v, _, rfl⟩; exact v.2
      have hmap_H : permMapGraph (haarLiftAutHom H βH * haarRightUpper h₀)
          (haarGraph H (Subtype.val ⁻¹' S)) =
          haarGraph H (Subtype.val ⁻¹' (Subtype.val '' V_H)) := by
        rw [Set.preimage_image_eq V_H Subtype.val_injective, permMapGraph_mul,
          permMapGraph_haarRightUpper, permMapGraph_haarLiftAut]
      exact permMapGraph_liftComponentPermToHaar hSH hV_sub hmap_H
    have hc₀_twin_H : c₀ ∈ cayleyTwinSubgroup A (Subtype.val '' V_H) := by
      rw [mem_cayleyTwinSubgroup_iff]; intro y
      by_cases hy : y ∈ H
      · let yH : H := ⟨y, hy⟩
        have hmem_iff (z : H) : (z : A) ∈ Subtype.val '' V_H ↔ z ∈ V_H :=
          ⟨fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
        change ((yH * ⟨c₀, hc₀_H⟩ : H) : A) ∈ Subtype.val '' V_H ↔
          (yH : A) ∈ Subtype.val '' V_H
        rw [hmem_iff, hmem_iff]
        have h3pow : 3 * (Multiplicative.toAdd (βH⁻¹ ⟨c₀, hc₀_H⟩).1).1 = 0 := by
          have hpowc : (⟨c₀, hc₀_H⟩ : H) ^ 3 = 1 := by
            apply Subtype.ext; change c₀ ^ 3 = 1; apply Multiplicative.toAdd.injective
            change (3 : ℕ) • ((3 : ZMod 9), (0 : ZMod 3)) = (0, 0); decide
          have hpowb : (βH⁻¹ ⟨c₀, hc₀_H⟩) ^ 3 = 1 := by
            rw [← map_pow, hpowc, map_one]
          have heq := congrArg (fun u : H ↦ (Multiplicative.toAdd u.1).1) hpowb
          change (3 : ℕ) • (Multiplicative.toAdd (βH⁻¹ ⟨c₀, hc₀_H⟩).1).1 = 0 at heq
          have hdec : ∀ z : ZMod 9, (3 : ℕ) • z = 0 → 3 * z = 0 := by decide
          exact hdec _ heq
        have hbi (x : H) : βH⁻¹ (βH x) = x := by
          change (βH⁻¹ * βH) x = x; rw [inv_mul_cancel]; rfl
        have hbi2 (x : H) : βH (βH⁻¹ x) = x := by
          change (βH * βH⁻¹) x = x; rw [mul_inv_cancel]; rfl
        have heqv (z : H) : z ∈ V_H ↔
            3 * (Multiplicative.toAdd (βH⁻¹ z * h₀).1).1 ≠ 0 := by
          simp only [V_H, Set.mem_image, Set.mem_mul, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, ⟨u, hu, r, rfl, rfl⟩, rfl⟩
            rw [hbi, inv_mul_cancel_right]
            exact hu.1
          · intro h3
            refine ⟨βH⁻¹ z * h₀ * h₀⁻¹,
              ⟨βH⁻¹ z * h₀, ⟨h3, (βH⁻¹ z * h₀).2⟩, h₀⁻¹, rfl, rfl⟩, ?_⟩
            rw [mul_inv_cancel_right, hbi2]
        rw [heqv, heqv]
        have hmul_assoc : βH⁻¹ (yH * ⟨c₀, hc₀_H⟩) * h₀ =
            (βH⁻¹ yH * h₀) * βH⁻¹ ⟨c₀, hc₀_H⟩ := by
          rw [map_mul, mul_assoc, mul_comm (βH⁻¹ ⟨c₀, hc₀_H⟩) h₀, ← mul_assoc]
        rw [hmul_assoc]
        change 3 * ((Multiplicative.toAdd (βH⁻¹ yH * h₀).1).1 +
          (Multiplicative.toAdd (βH⁻¹ ⟨c₀, hc₀_H⟩).1).1) ≠ 0 ↔
          3 * (Multiplicative.toAdd (βH⁻¹ yH * h₀).1).1 ≠ 0
        rw [mul_add, h3pow, add_zero]
      · have hnot1 : y * c₀ ∉ Subtype.val '' V_H := by
          rintro ⟨v, _, hv⟩
          exact hy (by
            rw [← mul_inv_cancel_right y c₀, ← hv]
            exact H.mul_mem v.2 (H.inv_mem hc₀_H))
        have hnot2 : y ∉ Subtype.val '' V_H := fun ⟨v, _, hv⟩ ↦ hy (hv ▸ v.2)
        exact iff_of_false hnot1 hnot2
    let δ := liftCosetComponentEquiv α_Q ω_K
    let Γ₁ : SimpleGraph (ZMod 2 × A) :=
      permMapGraph (δ⁻¹ * liftComponentPermToHaar H (haarLiftAutHom H βH * haarRightUpper h₀) *
        (haarRightUpper (1 : A))⁻¹) (haarGraph A S)
    have hΓ₁_eq : Γ₁ = permMapGraph δ⁻¹ (haarGraph A (Subtype.val '' V_H)) := by
      dsimp [Γ₁]; rw [haarRightUpper_one, inv_one, mul_one, permMapGraph_mul, hlift_H]
    have hΓ₁_twin : Γ₁.neighborSet (0, 1) = Γ₁.neighborSet (0, c₀) := by
      ext u; rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hΓ₁_eq,
        permMapGraph_adj, permMapGraph_adj, inv_inv]
      have hδ01 : δ (0, 1) = (0, 1) :=
        liftCosetComponentEquiv_fix_zero_one hα1 hω_rel.1
      have hδc₀ : δ (0, c₀) = (0, c₀) := by
        have h := liftCosetComponentEquiv_apply_coe hα1 ω_K 0 ⟨c₀, hc₀_K⟩
        rw [hωK_c₀] at h; exact h
      rw [hδ01, hδc₀]
      rcases u with ⟨i, y⟩; rcases zmodTwo_cases i with rfl | rfl
      · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
      · have hδ1y : δ (1, y) = (1, (δ (1, y)).2) := Prod.ext rfl rfl
        rw [hδ1y, haarGraph_adj_zero_one, haarGraph_adj_zero_one, inv_one, one_mul]
        have hcomm : c₀⁻¹ * (δ (1, y)).2 = (δ (1, y)).2 * c₀⁻¹ := mul_comm _ _
        have hc₀_inv_twin : c₀⁻¹ ∈ cayleyTwinSubgroup A (Subtype.val '' V_H) :=
          inv_mem hc₀_twin_H
        rw [mem_cayleyTwinSubgroup_iff] at hc₀_inv_twin
        rw [hcomm]; exact (hc₀_inv_twin _).symm
    rcases hψA with ⟨iA, γA, gA, rfl⟩
    let σ' : Equiv.Perm (ZMod 2 × A) :=
      (if iA = 0 then 1 else haarSwap A) * haarLiftAutHom A γA * haarRightUpper gA *
        haarRightUpper b
    have hσ'01 : σ' (0, 1) = (iA, 1) := by
      rcases zmodTwo_cases iA with rfl | rfl <;> simp [σ']
    have hσ'c₀ : σ' (0, c₀) = (iA, γA c₀) := by
      rcases zmodTwo_cases iA with rfl | rfl <;> simp [σ', one_ne_zero]
    have hσ'_map : permMapGraph σ' Γ₁ = haarGraph A T := by
      rw [← hmap]; dsimp only [σ', Γ₁, δ]; simp only [permMapGraph_mul, mul_assoc]
    have hT_twin :
        (haarGraph A T).neighborSet (iA, 1) = (haarGraph A T).neighborSet (iA, γA c₀) := by
      rw [← hσ'_map, ← hσ'01, ← hσ'c₀]
      ext u; obtain ⟨v, rfl⟩ := σ'.surjective u
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet,
        permMapGraph_adj_apply, permMapGraph_adj_apply]
      have hnb := Set.ext_iff.mp hΓ₁_twin v
      rwa [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet] at hnb
    have hγc₀_twin : γA c₀ ∈ cayleyTwinSubgroup A T := by
      rw [mem_cayleyTwinSubgroup_iff]; intro y
      rcases zmodTwo_cases iA with rfl | rfl
      · have hnb := Set.ext_iff.mp hT_twin (1, y * γA c₀)
        have hmul : (γA c₀)⁻¹ * (y * γA c₀) = y := by
          rw [mul_comm y (γA c₀), inv_mul_cancel_left]
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one,
          haarGraph_adj_zero_one, inv_one, one_mul, hmul] at hnb
        exact hnb
      · have hnb := Set.ext_iff.mp hT_twin (0, y⁻¹)
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, haarGraph_adj_one_zero,
          haarGraph_adj_one_zero, inv_inv, mul_one] at hnb
        exact hnb.symm
    have hγc₀_1 : (Multiplicative.toAdd (γA c₀)).1 = 0 := by
      rw [mem_cayleyTwinSubgroup_iff] at hγc₀_twin
      have hm := fun a1 a2 ↦ hγc₀_twin (Multiplicative.ofAdd (a1, a2))
      exact (z9z3_twin_T_check (Multiplicative.toAdd (γA c₀)).1
        (Multiplicative.toAdd (γA c₀)).2).mp (fun a1 a2 ↦ hm a1 a2)
    have hγc₀_2 : (Multiplicative.toAdd (γA c₀)).2 = 0 := by
      have hc₀_pow : c₀ = (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) ^ 3 :=
        Multiplicative.toAdd.injective (by decide)
      rw [hc₀_pow, map_pow, toAdd_pow]
      exact z3_three_nsmul _
    have hγc₀_eq_one : γA c₀ = 1 :=
      Multiplicative.toAdd.injective (Prod.ext hγc₀_1 hγc₀_2)
    exact hc₀_ne (γA.injective (hγc₀_eq_one.trans (map_one γA).symm))
  · exfalso
    have hfst := congrArg Prod.fst hψH1
    simp only [one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarRightUpper_apply_zero,
      haarLiftAutHom_apply, haarSwap_apply] at hfst
    exact one_ne_zero hfst

end DisconnectedCounterexamples

end Papers.arxiv_2411_07652
