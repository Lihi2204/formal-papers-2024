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

/-!
# Finite Counterexamples for Connected Wreath Block-Quotient Reductions

This module provides explicit finite counterexamples for Section 4 Case 2 (Lemmas 4.19 and 4.20)
of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under standard Lean axioms:

1. `lemma_4_19_fixed_relabeling_counterexample` on `Multiplicative (ZMod 4 × ZMod 2)`:
   certifies that a single fixed relabeling `δ_E` per quotient group `E = A / K` fails when `E`
   admits two `Aut(E)`-inequivalent Haar graphs isomorphic to `haarGraph (A / C) (π_C '' S)`.
2. `lemma_4_20_missing_mulAut_counterexample` on `Multiplicative (ZMod 3 × ZMod 3)`:
   certifies that unmultiplied `C`-coset extensions miss isomorphic Haar graphs with a distinct
   twin subgroup `K ≠ C`.

## Main declarations

* `Papers.«arxiv-2411.07652».lemma_4_19_fixed_relabeling_counterexample`
* `Papers.«arxiv-2411.07652».lemma_4_20_missing_mulAut_counterexample`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Lemma 4.19 (`\label{action unfaithful 1}`, L993–1000):
    `lemma_4_19_fixed_relabeling_counterexample`.
  * Section 4, Lemma 4.20 (`\label{action unfaithful 3}`, L1006–1008):
    `lemma_4_20_missing_mulAut_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

section ConnectedCounterexamples

private lemma haarGraph_neighborSet_eq_iff_coset {A : Type*} [CommGroup A] {S : Set A}
    (hS : S.Nonempty) (p q : ZMod 2 × A) :
    (haarGraph A S).neighborSet p = (haarGraph A S).neighborSet q ↔
      p.1 = q.1 ∧ QuotientGroup.mk' (cayleyTwinSubgroup A S) p.2 =
        QuotientGroup.mk' (cayleyTwinSubgroup A S) q.2 := by
  rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩; obtain ⟨s₀, hs₀⟩ := hS
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · simp only [true_and, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact neighborSet_zmodTwo_zero_eq_iff (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S) u v
  · refine iff_of_false (fun heq ↦ ?_) (fun h ↦ zero_ne_one h.1)
    have hw : (1, u * s₀) ∈ (haarGraph A S).neighborSet (0, u) := by
      rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs₀
    rw [heq, SimpleGraph.mem_neighborSet] at hw; exact haarGraph_not_adj_same S 1 v (u * s₀) hw
  · refine iff_of_false (fun heq ↦ ?_) (fun h ↦ one_ne_zero h.1)
    have hw : (1, v * s₀) ∈ (haarGraph A S).neighborSet (0, v) := by
      rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs₀
    rw [← heq, SimpleGraph.mem_neighborSet] at hw; exact haarGraph_not_adj_same S 1 u (v * s₀) hw
  · simp only [true_and, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact neighborSet_zmodTwo_one_eq_iff (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S) u v

private lemma graphIso_neighborSet_eq_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (Φ : Γ₁ ≃g Γ₂) (p q : V) :
    Γ₂.neighborSet (Φ p) = Γ₂.neighborSet (Φ q) ↔ Γ₁.neighborSet p = Γ₁.neighborSet q := by
  simp only [Set.ext_iff, SimpleGraph.mem_neighborSet]
  exact ⟨fun h z ↦ by have hz := h (Φ z); rwa [Φ.map_rel_iff, Φ.map_rel_iff] at hz,
    fun h z ↦ by obtain ⟨w, rfl⟩ := Φ.surjective z; rw [Φ.map_rel_iff, Φ.map_rel_iff]; exact h w⟩

private lemma haarGraph_quotient_adj_iff {A : Type*} [CommGroup A] {S : Set A} {H : Subgroup A}
    (hH : H ≤ cayleyTwinSubgroup A S) (p q : ZMod 2 × A) :
    (haarGraph (A ⧸ H) (QuotientGroup.mk' H '' S)).Adj
      (p.1, QuotientGroup.mk' H p.2) (q.1, QuotientGroup.mk' H q.2) ↔
      (haarGraph A S).Adj p q := by
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hH
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
  · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, ← map_inv, ← map_mul]
    exact Set.ext_iff.mp hsat (x⁻¹ * y)
  · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, ← map_inv, ← map_mul]
    exact Set.ext_iff.mp hsat (y⁻¹ * x)
  · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)

private def equivMapGraph {V W : Type*} (e : V ≃ W) (Γ : SimpleGraph V) : SimpleGraph W where
  Adj u v := Γ.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ Γ.loopless.irrefl _ h⟩

private lemma equivMapGraph_adj {V W : Type*} (e : V ≃ W) (Γ : SimpleGraph V) (u v : W) :
    (equivMapGraph e Γ).Adj u v ↔ Γ.Adj (e.symm u) (e.symm v) := Iff.rfl

private lemma equivMapGraph_of_coset_equiv {A : Type*} [CommGroup A] {S S' : Set A}
    {C K : Subgroup A} (hC : C ≤ cayleyTwinSubgroup A S) (hK : K ≤ cayleyTwinSubgroup A S')
    {e : ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ C)} {tA : Equiv.Perm (ZMod 2 × A)}
    (hdesc : ∀ (i : ZMod 2) (a : A),
      ((tA.symm (i, a)).1, QuotientGroup.mk' C (tA.symm (i, a)).2) = e (i, QuotientGroup.mk' K a))
    (htA : permMapGraph tA (haarGraph A S) = haarGraph A S') :
    equivMapGraph e (haarGraph (A ⧸ K) (QuotientGroup.mk' K '' S')) =
      haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S) := by
  have hmap_inv : permMapGraph tA.symm (haarGraph A S') = haarGraph A S := by
    have h := congrArg (permMapGraph tA⁻¹) htA
    rw [← permMapGraph_mul, inv_mul_cancel, permMapGraph_one] at h
    exact h.symm
  ext p q
  obtain ⟨u, rfl⟩ := e.surjective p; obtain ⟨v, rfl⟩ := e.surjective q
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K y
  rw [equivMapGraph_adj, e.symm_apply_apply, e.symm_apply_apply, ← hdesc i a, ← hdesc j b,
    haarGraph_quotient_adj_iff hC, haarGraph_quotient_adj_iff hK (i, a) (j, b)]
  conv_rhs => rw [← hmap_inv]
  exact (permMapGraph_adj_apply tA.symm (haarGraph A S') (i, a) (j, b)).symm

private lemma isHaarGraphSolvingSet_compl_singleton {D : Type*} [Group D] [Finite D]
    (hD : 2 ≤ Nat.card D) :
    let U : Set D := {q : D | q ≠ 1}
    (haarGraph D U).IsTwinFree ∧ IsHaarGraphSolvingSet D U (haarIsoSet D) := by
  classical
  intro U
  have hex_ne : ∃ d : D, d ≠ 1 := by
    by_contra hall; push Not at hall
    have hsub : Subsingleton D := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    have hle : Nat.card D ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have htf : (haarGraph D U).IsTwinFree := by
    rw [SimpleGraph.isTwinFree_iff]; intro p q hpq
    rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · by_contra hne; have huv : u ≠ v := fun h ↦ hne (congrArg _ h)
      have hm : (1, u) ∈ (haarGraph D U).neighborSet (0, v) := by
        rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one]
        exact fun h ↦ huv (eq_of_inv_mul_eq_one h).symm
      rw [← hpq, SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one] at hm
      exact hm (inv_mul_cancel u)
    · exfalso; obtain ⟨d, hd⟩ := hex_ne
      have hm : (1, u * d) ∈ (haarGraph D U).neighborSet (0, u) := by
        rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hd
      rw [hpq, SimpleGraph.mem_neighborSet] at hm; exact haarGraph_not_adj_same _ 1 _ _ hm
    · exfalso; obtain ⟨d, hd⟩ := hex_ne
      have hm : (1, v * d) ∈ (haarGraph D U).neighborSet (0, v) := by
        rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hd
      rw [← hpq, SimpleGraph.mem_neighborSet] at hm; exact haarGraph_not_adj_same _ 1 _ _ hm
    · by_contra hne; have huv : u ≠ v := fun h ↦ hne (congrArg _ h)
      have hm : (0, u) ∈ (haarGraph D U).neighborSet (1, v) := by
        rw [SimpleGraph.mem_neighborSet, haarGraph_adj_one_zero]
        exact fun h ↦ huv (eq_of_inv_mul_eq_one h)
      rw [← hpq, SimpleGraph.mem_neighborSet, haarGraph_adj_one_zero] at hm
      exact hm (inv_mul_cancel u)
  have hcard_ne (q : D) : Nat.card ({r : D | r ≠ q} : Set D) + 1 = Nat.card D := by
    let _ := Fintype.ofFinite D
    have hsplit : insert q ({r : D | r ≠ q} : Set D) = Set.univ := by ext r; simp [eq_or_ne]
    have hq : q ∉ ({r : D | r ≠ q} : Set D) := fun h ↦ h rfl
    have hnc := Set.ncard_insert_of_notMem hq (Set.toFinite _)
    rw [hsplit, Set.ncard_univ, ← Nat.card_coe_set_eq] at hnc
    exact hnc.symm
  have hSol : IsHaarGraphSolvingSet D U (haarIsoSet D) := by
    rw [← isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet]
    intro V; refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ _⟩⟩
    have hdegU (p : ZMod 2 × D) : Nat.card ((haarGraph D U).neighborSet p) =
        Nat.card ({r : D | r ≠ p.2} : Set D) := by
      rcases p with ⟨i, q⟩
      have hbij : (haarGraph D U).neighborSet (i, q) ≃ {r : D | r ≠ q} :=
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
      exact Nat.card_congr hbij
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
    ext q; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_ofPred_eq, U]
    refine ⟨?_, fun hqd ↦ ⟨q * d⁻¹, fun h ↦ hqd (eq_of_mul_inv_eq_one h), d, rfl, by simp⟩⟩
    rintro ⟨x, hx, y, hy, hxy⟩ hqd; rw [hy, hqd] at hxy
    exact hx (mul_right_cancel (hxy.trans (one_mul d).symm))
  exact ⟨htf, hSol⟩

/-! #### Finite Counterexample for Fixed Per-Quotient Relabeling -/

private def z4z2SwapFun (p : ZMod 4 × ZMod 2) : ZMod 4 × ZMod 2 :=
  ((p.1.val % 2 + 2 * p.2.val : ℕ), (p.1.val / 2 : ℕ))

private lemma z4z2_swap_left_inv : ∀ x : ZMod 4 × ZMod 2, z4z2SwapFun (z4z2SwapFun x) = x := by
  decide

private lemma z4z2_swap_adj_iff :
    ∀ u v : ZMod 4 × ZMod 2,
      (2 * ((-z4z2SwapFun u + (z4z2SwapFun v + (1, 0))).1 - 1) ≠ 0 ∨
        (-z4z2SwapFun u + (z4z2SwapFun v + (1, 0))).2 ≠ 0) ↔ (-u.1 + v.1 ≠ 0) := by
  decide

private lemma z4z2_ekc_left_inv :
    ∀ p : ZMod 2 × ZMod 2,
      let q : ZMod 4 := (p.1.val + 2 * p.2.val : ℕ)
      (((q.val % 2 : ℕ) : ZMod 2), ((q.val / 2 : ℕ) : ZMod 2)) = p := by decide

private lemma z4z2_ekc_right_inv :
    ∀ q : ZMod 4,
      let u : ZMod 2 := (q.val % 2 : ℕ); let v : ZMod 2 := (q.val / 2 : ℕ)
      ((u.val + 2 * v.val : ℕ) : ZMod 4) = q := by decide

private lemma z4_order4_f24_diff_ne :
    ∀ z : ZMod 4, (2 : ℕ) • z ≠ 0 →
      (-(((z.val % 2 : ℕ) : ZMod 2), ((z.val / 2 : ℕ) : ZMod 2)) +
        ((((z + 1).val % 2 : ℕ) : ZMod 2), (((z + 1).val / 2 : ℕ) : ZMod 2))) ≠ (1, 0) := by
  decide

private lemma z4z2_neg_add_one_check :
    ∀ a : ZMod 4, 2 * (-a + 1) = 0 ↔ 2 * (a - 1) = 0 := by decide

private lemma zmod2_neg_eq_zero_iff : ∀ b : ZMod 2, -b = 0 ↔ b = 0 := by decide

private lemma z4z2_twin_C_check :
    ∀ b : ZMod 4, (∀ a : ZMod 4, a + b ≠ 0 ↔ a ≠ 0) ↔ b = 0 := by decide

private lemma z4z2_twin_K_check :
    ∀ b1 : ZMod 4, ∀ b2 : ZMod 2,
      (∀ a1 : ZMod 4, ∀ a2 : ZMod 2,
        (2 * ((a1 + b1) - 1) ≠ 0 ∨ a2 + b2 ≠ 0) ↔ (2 * (a1 - 1) ≠ 0 ∨ a2 ≠ 0)) ↔
      (2 * b1 = 0 ∧ b2 = 0) := by decide

private lemma z4z2_two_mul_div2 :
    ∀ a : ZMod 4, 2 * a = 0 → ((2 * ((a.val / 2 : ℕ) : ZMod 2).val : ℕ) : ZMod 4) = a := by
  decide

private lemma z4z2_div2_two_mul :
    ∀ b : ZMod 2, ((((2 * b.val : ℕ) : ZMod 4).val / 2 : ℕ) : ZMod 2) = b := by decide

private lemma z4z2_mod2_add :
    ∀ a b : ZMod 4, (((a + b).val % 2 : ℕ) : ZMod 2) =
      ((a.val % 2 : ℕ) : ZMod 2) + ((b.val % 2 : ℕ) : ZMod 2) := by decide

private lemma z4z2_mod2_eq_zero_iff :
    ∀ a : ZMod 4, ((((a.val % 2 : ℕ) : ZMod 2) = 0) ↔ 2 * a = 0) := by decide

private lemma z4z2_mod2_cast_id :
    ∀ u : ZMod 2, (((((u.val : ℕ) : ZMod 4).val % 2 : ℕ) : ZMod 2) = u) := by decide

/-- Finite counterexample on `A = Multiplicative (ZMod 4 × ZMod 2)` showing that choosing a single
`E`-to-`D` Haar relabeling `δ_E` per quotient group `E = A / K` fails when `E` admits two
`Aut(E)`-inequivalent Haar graphs isomorphic to `haarGraph (A / C) (π_C '' S)`: for
`W' = {q | q ≠ mk' K (ofAdd (1, 0))}` and `S' = mk' K ⁻¹' W'`, `haarGraph A S ≃g haarGraph A S'`,
yet for every normalizer element `ν ∈ N(D_L)`, `(ν ∘ δ_E)(haarGraph E W')` is not a Haar graph
of `D` and no coset extension of `(ν ∘ δ_E)⁻¹` maps `haarGraph A S` to `haarGraph A S'`. -/
theorem lemma_4_19_fixed_relabeling_counterexample :
    let A := Multiplicative (ZMod 4 × ZMod 2)
    let C : Subgroup A :=
      { carrier := {x : A | x.toAdd.1 = 0}
        one_mem' := rfl
        mul_mem' := fun {x y} hx hy ↦ by
          change (x.toAdd + y.toAdd).1 = 0
          have hx0 : x.toAdd.1 = 0 := hx; have hy0 : y.toAdd.1 = 0 := hy
          simp [hx0, hy0]
        inv_mem' := fun {x} hx ↦ by
          change (-x.toAdd).1 = 0; have hx0 : x.toAdd.1 = 0 := hx; simp [hx0] }
    let K : Subgroup A :=
      { carrier := {x : A | 2 * x.toAdd.1 = 0 ∧ x.toAdd.2 = 0}
        one_mem' := by constructor <;> rfl
        mul_mem' := fun {x y} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ by
          change 2 * (x.toAdd + y.toAdd).1 = 0 ∧ (x.toAdd + y.toAdd).2 = 0
          have hx1' : 2 * x.toAdd.1 = 0 := hx1; have hy1' : 2 * y.toAdd.1 = 0 := hy1
          have hx2' : x.toAdd.2 = 0 := hx2; have hy2' : y.toAdd.2 = 0 := hy2
          exact ⟨by rw [Prod.fst_add, mul_add, hx1', hy1', add_zero], by simp [hx2', hy2']⟩
        inv_mem' := fun {x} ⟨hx1, hx2⟩ ↦ by
          change 2 * (-x.toAdd).1 = 0 ∧ (-x.toAdd).2 = 0
          have hx1' : 2 * x.toAdd.1 = 0 := hx1; have hx2' : x.toAdd.2 = 0 := hx2
          exact ⟨by rw [Prod.fst_neg, mul_neg, hx1', neg_zero], by simp [hx2']⟩ }
    let U : Set (A ⧸ C) := {q : A ⧸ C | q ≠ 1}
    let S : Set A := QuotientGroup.mk' C ⁻¹' U
    let W₁ : Set (A ⧸ K) := {q : A ⧸ K | q ≠ 1}
    let W' : Set (A ⧸ K) := {q : A ⧸ K | q ≠ QuotientGroup.mk' K (Multiplicative.ofAdd (1, 0))}
    let S' : Set A := QuotientGroup.mk' K ⁻¹' W'
    ∃ δ_E : ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ C),
      (haarGraph A S).Connected ∧ cayleyTwinSubgroup A S = C ∧
      K ≠ C ∧ Nat.card K = Nat.card C ∧
      (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).IsTwinFree ∧
      IsHaarGraphSolvingSet (A ⧸ C) (QuotientGroup.mk' C '' S) (haarIsoSet (A ⧸ C)) ∧
      (∃ e : haarGraph (A ⧸ K) W₁ ≃g haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S),
        e.toEquiv = δ_E) ∧
      Nonempty (haarGraph A S ≃g haarGraph A S') ∧
      (∀ ν ∈ Subgroup.normalizer
          (haarLeftRegSubgroup (A ⧸ C) : Set (Equiv.Perm (ZMod 2 × (A ⧸ C)))),
        ¬ ∃ (V : Set (A ⧸ C)) (e : haarGraph (A ⧸ K) W' ≃g haarGraph (A ⧸ C) V),
            e.toEquiv = δ_E.trans ν) ∧
      ¬ ∃ (ν : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)),
          ν ∈ Subgroup.normalizer
            (haarLeftRegSubgroup (A ⧸ C) : Set (Equiv.Perm (ZMod 2 × (A ⧸ C)))) ∧
          (∀ (i : ZMod 2) (a : A),
            ((tA (i, a)).1, QuotientGroup.mk' K (tA (i, a)).2) =
              (δ_E.trans ν).symm (i, QuotientGroup.mk' C a)) ∧
          permMapGraph tA (haarGraph A S) = haarGraph A S' := by
  intro A C K U S W₁ W' S'
  let φC : A →* Multiplicative (ZMod 4) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.toAdd.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hkerC : C.map (MulEquiv.refl A : A →* A) = φC.ker := by
    rw [MulEquiv.toMonoidHom_refl, Subgroup.map_id]; ext x
    simp only [MonoidHom.mem_ker, φC, MonoidHom.coe_mk, OneHom.coe_mk]
    exact ⟨fun hx ↦ by change Multiplicative.ofAdd x.toAdd.1 = 1; rw [hx]; rfl,
      fun hx ↦ Multiplicative.ofAdd.injective hx⟩
  let eD : (A ⧸ C) ≃* Multiplicative (ZMod 4) :=
    (QuotientGroup.congr C φC.ker (MulEquiv.refl A) hkerC).trans
      (QuotientGroup.quotientKerEquivOfSurjective φC fun z ↦
        ⟨Multiplicative.ofAdd (z.toAdd, 0), rfl⟩)
  let φK : A →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((x.toAdd.1.val % 2 : ℕ) : ZMod 2), x.toAdd.2)
      map_one' := by
        change Multiplicative.ofAdd ((((0 : ZMod 4).val % 2 : ℕ) : ZMod 2), (0 : ZMod 2)) = 1
        simp only [ZMod.val_zero, Nat.zero_mod, Nat.cast_zero]; rfl
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective
        (Prod.ext (z4z2_mod2_add x.toAdd.1 y.toAdd.1) rfl) }
  have hkerK : K.map (MulEquiv.refl A : A →* A) = φK.ker := by
    rw [MulEquiv.toMonoidHom_refl, Subgroup.map_id]; ext x
    simp only [MonoidHom.mem_ker, φK, MonoidHom.coe_mk, OneHom.coe_mk]
    change (2 * x.toAdd.1 = 0 ∧ x.toAdd.2 = 0) ↔
      Multiplicative.ofAdd (((x.toAdd.1.val % 2 : ℕ) : ZMod 2), x.toAdd.2) = 1
    rw [show (1 : Multiplicative (ZMod 2 × ZMod 2)) = Multiplicative.ofAdd (0, 0) from rfl,
      Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq, z4z2_mod2_eq_zero_iff]
  have hφK_surj : Function.Surjective φK := fun z ↦
    ⟨Multiplicative.ofAdd ((z.toAdd.1.val : ℕ), z.toAdd.2), Multiplicative.toAdd.injective
      (Prod.ext (z4z2_mod2_cast_id z.toAdd.1) rfl)⟩
  let eE : (A ⧸ K) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.congr K φK.ker (MulEquiv.refl A) hkerK).trans
      (QuotientGroup.quotientKerEquivOfSurjective φK hφK_surj)
  let f24 : ZMod 2 × ZMod 2 ≃ ZMod 4 :=
    { toFun := fun p ↦ (p.1.val + 2 * p.2.val : ℕ)
      invFun := fun q ↦ ((q.val % 2 : ℕ), (q.val / 2 : ℕ))
      left_inv := z4z2_ekc_left_inv, right_inv := z4z2_ekc_right_inv }
  let eKE : (A ⧸ K) ≃ (A ⧸ C) :=
    (eE.toEquiv.trans Multiplicative.toAdd).trans
      ((f24.trans Multiplicative.ofAdd).trans eD.symm.toEquiv)
  let δ_E : ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ C) := Equiv.prodCongr (Equiv.refl (ZMod 2)) eKE
  have hS_iff (x : A) : x ∈ S ↔ x.toAdd.1 ≠ 0 := by
    change QuotientGroup.mk' C x ≠ 1 ↔ x.toAdd.1 ≠ 0
    rw [ne_eq, ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; rfl
  have hS'_iff (x : A) : x ∈ S' ↔ (2 * (x.toAdd.1 - 1) ≠ 0 ∨ x.toAdd.2 ≠ 0) := by
    change QuotientGroup.mk' K x ≠ QuotientGroup.mk' K (Multiplicative.ofAdd (1, 0)) ↔ _
    rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hm : x⁻¹ * Multiplicative.ofAdd (1, 0) ∈ K ↔ 2 * (x.toAdd.1 - 1) = 0 ∧ x.toAdd.2 = 0 := by
      change 2 * (Multiplicative.toAdd (x⁻¹ * Multiplicative.ofAdd (1, 0))).1 = 0 ∧
        (Multiplicative.toAdd (x⁻¹ * Multiplicative.ofAdd (1, 0))).2 = 0 ↔ _
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_zero,
        z4z2_neg_add_one_check, zmod2_neg_eq_zero_iff]
    rw [hm, not_and_or]
  have hC_twin : cayleyTwinSubgroup A S = C := by
    ext x; rw [mem_cayleyTwinSubgroup_iff]
    change (∀ y : A, (y * x) ∈ S ↔ y ∈ S) ↔ x.toAdd.1 = 0
    simp_rw [hS_iff]; change (∀ y : A, (y.toAdd + x.toAdd).1 ≠ 0 ↔ y.toAdd.1 ≠ 0) ↔ x.toAdd.1 = 0
    rw [← z4z2_twin_C_check x.toAdd.1]
    exact ⟨fun h a ↦ h (Multiplicative.ofAdd (a, 0)), fun h y ↦ h y.toAdd.1⟩
  have hK_twin : cayleyTwinSubgroup A S' = K := by
    ext x; rw [mem_cayleyTwinSubgroup_iff]
    change (∀ y : A, (y * x) ∈ S' ↔ y ∈ S') ↔ (2 * x.toAdd.1 = 0 ∧ x.toAdd.2 = 0)
    simp_rw [hS'_iff]; rw [← z4z2_twin_K_check x.toAdd.1 x.toAdd.2]
    exact ⟨fun h a1 a2 ↦ h (Multiplicative.ofAdd (a1, a2)), fun h y ↦ h y.toAdd.1 y.toAdd.2⟩
  have hK_ne_C : K ≠ C := fun h ↦ by
    have hm : Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) ∈ K := by
      change 2 * (2 : ZMod 4) = 0 ∧ (0 : ZMod 2) = 0; decide
    rw [h] at hm; exact (by decide : (2 : ZMod 4) ≠ 0) hm
  have hcard_K : Nat.card K = 2 := by
    let e2 : K ≃ ZMod 2 :=
      { toFun := fun x ↦ (x.1.toAdd.1.val / 2 : ℕ)
        invFun := fun b ↦ ⟨Multiplicative.ofAdd ((2 * b.val : ℕ), 0), by
          change 2 * ((2 * b.val : ℕ) : ZMod 4) = 0 ∧ (0 : ZMod 2) = 0
          fin_cases b <;> decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
          have hmem : 2 * x.toAdd.1 = 0 ∧ x.toAdd.2 = 0 := hx
          apply Prod.ext
          · dsimp only; exact z4z2_two_mul_div2 x.toAdd.1 hmem.1
          · exact hmem.2.symm))
        right_inv := fun b ↦ z4z2_div2_two_mul b }
    rw [Nat.card_congr e2, Nat.card_zmod]
  have hcard_C : Nat.card C = 2 := by
    let e2 : C ≃ ZMod 2 :=
      { toFun := fun x ↦ x.1.toAdd.2
        invFun := fun b ↦ ⟨Multiplicative.ofAdd (0, b), rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective
          (Prod.ext ((hx : x.toAdd.1 = 0).symm) rfl))
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e2, Nat.card_zmod]
  have hconn : (haarGraph A S).Connected := by
    have hadj (u₁ : ZMod 4) (u₂ : ZMod 2) (v₁ : ZMod 4) (v₂ : ZMod 2) (h : v₁ - u₁ ≠ 0) :
        (haarGraph A S).Adj (0, Multiplicative.ofAdd (u₁, u₂))
          (1, Multiplicative.ofAdd (v₁, v₂)) := by
      rw [haarGraph_adj_zero_one, hS_iff]; change -u₁ + v₁ ≠ 0; rwa [add_comm, ← sub_eq_add_neg]
    have hreach (r : ZMod 2 × A) : (haarGraph A S).Reachable (0, 1) r := by
      rcases r with ⟨i, x⟩; rcases hxa : x.toAdd with ⟨a, b⟩
      have hx' : x = Multiplicative.ofAdd (a, b) := by rw [← hxa]; rfl
      subst hx'; rcases zmodTwo_cases i with rfl | rfl <;> fin_cases a
      · exact (hadj 0 0 1 0 (by decide)).reachable.trans (hadj 0 b 1 0 (by decide)).symm.reachable
      · exact (hadj 0 0 2 0 (by decide)).reachable.trans (hadj 1 b 2 0 (by decide)).symm.reachable
      · exact (hadj 0 0 1 0 (by decide)).reachable.trans (hadj 2 b 1 0 (by decide)).symm.reachable
      · exact (hadj 0 0 1 0 (by decide)).reachable.trans (hadj 3 b 1 0 (by decide)).symm.reachable
      · exact ((hadj 0 0 1 0 (by decide)).reachable.trans
          (hadj 2 0 1 0 (by decide)).symm.reachable).trans (hadj 2 0 0 b (by decide)).reachable
      · exact (hadj 0 0 1 b (by decide)).reachable
      · exact (hadj 0 0 2 b (by decide)).reachable
      · exact (hadj 0 0 3 b (by decide)).reachable
    exact ⟨fun p q ↦ (hreach p).symm.trans (hreach q)⟩
  have hU_eq : QuotientGroup.mk' C '' S = U := by
    ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C q
    simp only [Set.mem_image, U, Set.mem_ofPred_eq, ne_eq, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    refine ⟨?_, fun hx ↦ ⟨x, (hS_iff x).mpr hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩ hx0; have h0 : -y.toAdd.1 + x.toAdd.1 = 0 := QuotientGroup.eq.mp hyx
    rw [hx0, add_zero, neg_eq_zero] at h0; exact (hS_iff y).mp hy h0
  have hcard_D : Nat.card (A ⧸ C) = 4 := by
    rw [Nat.card_congr eD.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨htf_D, hSol_D⟩ := isHaarGraphSolvingSet_compl_singleton (by rw [hcard_D]; decide)
  change (haarGraph (A ⧸ C) U).IsTwinFree at htf_D
  change IsHaarGraphSolvingSet (A ⧸ C) U (haarIsoSet (A ⧸ C)) at hSol_D
  rw [← hU_eq] at htf_D hSol_D
  have hrel_W₁ : ∃ e : haarGraph (A ⧸ K) W₁ ≃g haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S),
      e.toEquiv = δ_E := by
    refine ⟨{ toEquiv := δ_E, map_rel_iff' := fun {p q} ↦ ?_ }, rfl⟩
    rw [hU_eq]; rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
    · change (haarGraph (A ⧸ C) U).Adj (0, eKE x) (1, eKE y) ↔
        (haarGraph (A ⧸ K) W₁).Adj (0, x) (1, y)
      rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one]
      change (eKE x)⁻¹ * eKE y ≠ 1 ↔ x⁻¹ * y ≠ 1
      rw [ne_eq, ne_eq, inv_mul_eq_one, inv_mul_eq_one, eKE.injective.eq_iff]
    · change (haarGraph (A ⧸ C) U).Adj (1, eKE x) (0, eKE y) ↔
        (haarGraph (A ⧸ K) W₁).Adj (1, x) (0, y)
      rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero]
      change (eKE y)⁻¹ * eKE x ≠ 1 ↔ y⁻¹ * x ≠ 1
      rw [ne_eq, ne_eq, inv_mul_eq_one, inv_mul_eq_one, eKE.injective.eq_iff]
    · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)
  have hiso_SS' : Nonempty (haarGraph A S ≃g haarGraph A S') := by
    let sw : Equiv.Perm A :=
      { toFun := fun x ↦ Multiplicative.ofAdd (z4z2SwapFun x.toAdd)
        invFun := fun x ↦ Multiplicative.ofAdd (z4z2SwapFun x.toAdd)
        left_inv := fun x ↦ Multiplicative.toAdd.injective (z4z2_swap_left_inv x.toAdd)
        right_inv := fun x ↦ Multiplicative.toAdd.injective (z4z2_swap_left_inv x.toAdd) }
    let Φ : ZMod 2 × A ≃ ZMod 2 × A :=
      { toFun := fun ⟨i, x⟩ ↦ (i, if i = 0 then sw x else sw x * Multiplicative.ofAdd (1, 0))
        invFun := fun ⟨i, x⟩ ↦
          (i, if i = 0 then sw.symm x else sw.symm (x * (Multiplicative.ofAdd (1, 0))⁻¹))
        left_inv := fun ⟨i, x⟩ ↦ by rcases zmodTwo_cases i with rfl | rfl <;> simp
        right_inv := fun ⟨i, x⟩ ↦ by rcases zmodTwo_cases i with rfl | rfl <;> simp }
    refine ⟨{ toEquiv := Φ, map_rel_iff' := fun {p q} ↦ ?_ }⟩
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
    · change (haarGraph A S').Adj (0, sw x) (1, sw y * Multiplicative.ofAdd (1, 0)) ↔
        (haarGraph A S).Adj (0, x) (1, y)
      rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, hS_iff, hS'_iff]
      exact z4z2_swap_adj_iff x.toAdd y.toAdd
    · change (haarGraph A S').Adj (1, sw x * Multiplicative.ofAdd (1, 0)) (0, sw y) ↔
        (haarGraph A S).Adj (1, x) (0, y)
      rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, hS_iff, hS'_iff]
      exact z4z2_swap_adj_iff y.toAdd x.toAdd
    · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)
  have hno_haar_eqv : ∀ ν ∈ Subgroup.normalizer
      (haarLeftRegSubgroup (A ⧸ C) : Set (Equiv.Perm (ZMod 2 × (A ⧸ C)))),
      permMapGraph ν (equivMapGraph δ_E (haarGraph (A ⧸ K) W')) ∉
        Set.range (haarGraph (A ⧸ C)) := by
    rintro ν hν ⟨V, hV⟩
    let d₁ : A ⧸ C := eD.symm (Multiplicative.ofAdd 1)
    let L₁ : Equiv.Perm (ZMod 2 × (A ⧸ C)) := haarLeftTrans d₁
    obtain ⟨d, hd_raw⟩ := (Subgroup.mem_normalizer_iff.mp (inv_mem hν) L₁).mp ⟨d₁, rfl⟩
    have hd : ν⁻¹ * L₁ * ν = haarLeftTrans d := by
      change haarLeftTrans d = ν⁻¹ * L₁ * (ν⁻¹)⁻¹ at hd_raw
      rw [inv_inv] at hd_raw; exact hd_raw.symm
    have hconj_aut : haarLeftTrans d ∈
        objAutSubgroup (equivMapGraph δ_E (haarGraph (A ⧸ K) W')) := by
      rw [mem_objAutSubgroup_iff, perm_smul_simpleGraph, ← hd]
      have h1 : permMapGraph (ν⁻¹ * L₁ * ν) (equivMapGraph δ_E (haarGraph (A ⧸ K) W')) =
          permMapGraph (ν⁻¹ * L₁)
            (permMapGraph ν (equivMapGraph δ_E (haarGraph (A ⧸ K) W'))) :=
        permMapGraph_mul (ν⁻¹ * L₁) ν _
      have hL₁_aut : permMapGraph L₁ (haarGraph (A ⧸ C) V) = haarGraph (A ⧸ C) V :=
        isHaarObject_haarGraph (A ⧸ C) V ⟨d₁, rfl⟩
      rw [h1, ← hV, permMapGraph_mul, hL₁_aut, hV, ← permMapGraph_mul, inv_mul_cancel,
        permMapGraph_one]
    have hd_sq : d ^ 2 ≠ 1 := fun hd2 ↦ by
      have hL1_sq : L₁ ^ 2 = 1 := by
        have h1 : ν⁻¹ * L₁ ^ 2 * ν = haarLeftTrans (d ^ 2) := by
          rw [← haarLeftRegHom_def (A ⧸ C) (d ^ 2), map_pow, haarLeftRegHom_def, ← hd, sq, sq]
          group
        rw [hd2, ← haarLeftRegHom_def, map_one] at h1
        simpa [mul_assoc] using congrArg (fun g ↦ ν * g * ν⁻¹) h1
      have h11 : (L₁ ^ 2) (0, 1) = (0, d₁ * d₁) := by
        change haarLeftTrans d₁ (haarLeftTrans d₁ (0, 1)) = (0, d₁ * d₁); simp
      rw [hL1_sq, Equiv.Perm.one_apply] at h11
      have h11' : eD (d₁ * d₁) = eD 1 := congrArg eD (congrArg Prod.snd h11).symm
      rw [map_mul, map_one] at h11'
      exact absurd (Multiplicative.ofAdd.injective (by simpa [d₁] using h11')) (by decide)
    let k10 : A ⧸ K := eE.symm (Multiplicative.ofAdd (1, 0))
    have heE_mk (x : A) : eE (QuotientGroup.mk' K x) = φK x := by
      change QuotientGroup.quotientKerEquivOfSurjective φK hφK_surj
        (QuotientGroup.congr K φK.ker (MulEquiv.refl A) hkerK (QuotientGroup.mk x)) = φK x
      rw [QuotientGroup.congr_mk]; rfl
    have hk10 : k10 = QuotientGroup.mk' K (Multiplicative.ofAdd (1, 0)) := by
      apply eE.injective; rw [heE_mk]; dsimp [k10]; rw [eE.apply_symm_apply]
      apply Multiplicative.toAdd.injective; decide
    have hnot_adj :
        ¬ (equivMapGraph δ_E (haarGraph (A ⧸ K) W')).Adj (0, eKE 1) (1, eKE k10) := by
      rw [equivMapGraph_adj]
      have hsym : ∀ p : ZMod 2 × (A ⧸ C), δ_E.symm p = (p.1, eKE.symm p.2) := fun _ ↦ rfl
      rw [hsym, hsym, eKE.symm_apply_apply, eKE.symm_apply_apply, haarGraph_adj_zero_one]
      change ¬ (1 : A ⧸ K)⁻¹ * k10 ∈ W'
      rw [inv_one, one_mul, hk10]; simp [W']
    have hnot_shift :
        ¬ (equivMapGraph δ_E (haarGraph (A ⧸ K) W')).Adj (0, d * eKE 1) (1, d * eKE k10) := by
      intro hadj; apply hnot_adj
      have hm : permMapGraph (haarLeftTrans d) (equivMapGraph δ_E (haarGraph (A ⧸ K) W')) =
          equivMapGraph δ_E (haarGraph (A ⧸ K) W') := hconj_aut
      have h_inv :
          (permMapGraph (haarLeftTrans d) (equivMapGraph δ_E (haarGraph (A ⧸ K) W'))).Adj
            (haarLeftTrans d (0, eKE 1)) (haarLeftTrans d (1, eKE k10)) := by
        change (permMapGraph (haarLeftTrans d)
          (equivMapGraph δ_E (haarGraph (A ⧸ K) W'))).Adj (0, d * eKE 1) (1, d * eKE k10)
        rw [hm]; exact hadj
      rwa [permMapGraph_adj_apply] at h_inv
    rw [equivMapGraph_adj] at hnot_shift
    have hsym : ∀ p : ZMod 2 × (A ⧸ C), δ_E.symm p = (p.1, eKE.symm p.2) := fun _ ↦ rfl
    rw [hsym, hsym, haarGraph_adj_zero_one] at hnot_shift
    have heq_k10 : (eKE.symm (d * eKE 1))⁻¹ * eKE.symm (d * eKE k10) = k10 := by
      by_contra hne; apply hnot_shift; change _ ≠ QuotientGroup.mk' K _; rwa [← hk10]
    let z : ZMod 4 := (eD d).toAdd
    have hz : eD d = Multiplicative.ofAdd z := (ofAdd_toAdd (eD d)).symm
    have hz_ord : (2 : ℕ) • z ≠ 0 := fun h ↦ hd_sq (eD.injective (by
      rw [map_pow, map_one, hz]; exact Multiplicative.toAdd.injective h))
    have heKE_1 : eKE 1 = eD.symm (Multiplicative.ofAdd 0) := by simp [eKE, f24]
    have heKE_k10 : eKE k10 = eD.symm (Multiplicative.ofAdd 1) := by
      change eD.symm (Multiplicative.ofAdd
        (f24 (eE (eE.symm (Multiplicative.ofAdd (1, 0)))).toAdd)) =
        eD.symm (Multiplicative.ofAdd 1)
      rw [eE.apply_symm_apply, toAdd_ofAdd]
      exact congrArg (fun w ↦ eD.symm (Multiplicative.ofAdd w)) (by decide)
    have heKE_symm (w : ZMod 4) : (eE (eKE.symm (eD.symm (Multiplicative.ofAdd w)))).toAdd =
        f24.symm w := by
      change (eE.toEquiv (eE.toEquiv.symm (Multiplicative.toAdd.symm
        (f24.symm (Multiplicative.ofAdd.symm
          (eD.symm.toEquiv.symm (eD.symm.toEquiv (Multiplicative.ofAdd w)))))))).toAdd =
        f24.symm w
      rw [eD.symm.toEquiv.symm_apply_apply, Multiplicative.ofAdd.symm_apply_apply,
        eE.toEquiv.apply_symm_apply, Multiplicative.toAdd.apply_symm_apply]
    have h1_eq : eKE.symm (d * eKE 1) = eKE.symm (eD.symm (Multiplicative.ofAdd z)) := by
      congr 1; apply eD.injective
      rw [map_mul, hz, heKE_1, eD.apply_symm_apply, eD.apply_symm_apply]
      change Multiplicative.ofAdd (z + 0) = _; rw [add_zero]
    have h2_eq : eKE.symm (d * eKE k10) = eKE.symm (eD.symm (Multiplicative.ofAdd (z + 1))) := by
      congr 1; apply eD.injective
      rw [map_mul, hz, heKE_k10, eD.apply_symm_apply, eD.apply_symm_apply]; rfl
    have hdiff := congrArg (fun x : A ⧸ K ↦ (eE x).toAdd) heq_k10
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, h1_eq, h2_eq, heKE_symm, heKE_symm] at hdiff
    have hrhs : (eE k10).toAdd = (1, 0) := by simp [k10]
    rw [hrhs] at hdiff
    exact z4_order4_f24_diff_ne z hz_ord hdiff
  have hno_haar : ∀ ν ∈ Subgroup.normalizer
      (haarLeftRegSubgroup (A ⧸ C) : Set (Equiv.Perm (ZMod 2 × (A ⧸ C)))),
      ¬ ∃ (V : Set (A ⧸ C)) (e : haarGraph (A ⧸ K) W' ≃g haarGraph (A ⧸ C) V),
          e.toEquiv = δ_E.trans ν := by
    rintro ν hν ⟨V, e, he⟩
    apply hno_haar_eqv ν hν ⟨V, ?_⟩
    ext p q
    have hsymm (r : ZMod 2 × (A ⧸ C)) : e.symm r = δ_E.symm (ν⁻¹ r) := by
      change e.toEquiv.symm r = (δ_E.trans ν).symm r; rw [he]
    rw [permMapGraph_adj, equivMapGraph_adj, ← e.symm.map_rel_iff, hsymm, hsymm]
  have hno_ext : ¬ ∃ (ν : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)),
      ν ∈ Subgroup.normalizer
        (haarLeftRegSubgroup (A ⧸ C) : Set (Equiv.Perm (ZMod 2 × (A ⧸ C)))) ∧
      (∀ (i : ZMod 2) (a : A),
        ((tA (i, a)).1, QuotientGroup.mk' K (tA (i, a)).2) =
          (δ_E.trans ν).symm (i, QuotientGroup.mk' C a)) ∧
      permMapGraph tA (haarGraph A S) = haarGraph A S' := by
    rintro ⟨ν, tA, hν, hdesc, hmap⟩
    apply hno_haar_eqv ν hν ⟨QuotientGroup.mk' C '' S, ?_⟩
    have hdesc' (i : ZMod 2) (a : A) :
        ((tA.symm (i, a)).1, QuotientGroup.mk' C (tA.symm (i, a)).2) =
          (δ_E.trans ν) (i, QuotientGroup.mk' K a) := by
      apply (δ_E.trans ν).symm.injective; rw [Equiv.symm_apply_apply]
      rw [← hdesc (tA.symm (i, a)).1 (tA.symm (i, a)).2, Prod.mk.eta, tA.apply_symm_apply]
    have hW'_eq : QuotientGroup.mk' K '' S' = W' := by
      ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
      simp only [Set.mem_image, S', Set.mem_preimage, QuotientGroup.mk'_apply]
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hpre : equivMapGraph (δ_E.trans ν) (haarGraph (A ⧸ K) W') =
        haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S) := by
      rw [← hW'_eq]
      exact equivMapGraph_of_coset_equiv (le_of_eq hC_twin.symm) (le_of_eq hK_twin.symm) hdesc' hmap
    have heq_comp : equivMapGraph (δ_E.trans ν) (haarGraph (A ⧸ K) W') =
        permMapGraph ν (equivMapGraph δ_E (haarGraph (A ⧸ K) W')) := rfl
    exact heq_comp ▸ hpre.symm
  exact ⟨δ_E, hconn, hC_twin, hK_ne_C, hcard_K.trans hcard_C.symm, htf_D, hSol_D, hrel_W₁,
    hiso_SS', hno_haar, hno_ext⟩

/-! #### Finite Counterexample for Unmultiplied Sylow Coset Extensions -/

private abbrev Z3Sq := Multiplicative (ZMod 3 × ZMod 3)

private lemma zmod3_nsmul_three : ∀ a : ZMod 3, 3 • a = 0 := by decide

private lemma z3sq_elemAbOrCyclic : IsElementaryAbelianOrCyclicSylow Z3Sq := by
  rw [isElementaryAbelianOrCyclicSylow_comm_iff]; intro p hp P
  by_cases hp3 : p = 3
  · subst hp3; right; intro x; apply Subtype.ext; apply Multiplicative.toAdd.injective
    exact Prod.ext (zmod3_nsmul_three x.1.toAdd.1) (zmod3_nsmul_three x.1.toAdd.2)
  · left
    have hcardA : Nat.card Z3Sq = 9 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hdvd : p ^ k ∣ 3 ^ 2 := by
      rw [show (3 : ℕ) ^ 2 = 9 by decide, ← hk, ← hcardA]
      exact (P : Subgroup Z3Sq).card_subgroup_dvd_card
    have hk0 : k = 0 := by
      by_contra hne
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp
        (hp.out.dvd_of_dvd_pow ((dvd_pow_self p hne).trans hdvd)))
    rw [hk0, pow_zero] at hk
    have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hk.le; infer_instance

/-- Counterexample on `A = Multiplicative (ZMod 3 × ZMod 3)` (`IsElementaryAbelianOrCyclicSylow A`)
with `S = {x | x.toAdd.2 ≠ 0}` and `S' = {x | x.toAdd.1 ≠ 0}`: `haarGraph A S` is connected with
order-`3` twin subgroup `C`, `haarGraph A S ≃g haarGraph A S'`, and `haarIsoSet (A ⧸ C)` is a
solving set for the quotient, yet no `C`-coset extension `tA` maps `haarGraph A S` to
`haarGraph A S'`. -/
theorem lemma_4_20_missing_mulAut_counterexample :
    let A := Multiplicative (ZMod 3 × ZMod 3)
    let S : Set A := {x : A | x.toAdd.2 ≠ 0}
    let S' : Set A := {x : A | x.toAdd.1 ≠ 0}
    let C := cayleyTwinSubgroup A S
    IsElementaryAbelianOrCyclicSylow A ∧ (haarGraph A S).Connected ∧ Nat.card C = 3 ∧
      Nonempty (haarGraph A S ≃g haarGraph A S') ∧
      IsHaarGraphSolvingSet (A ⧸ C) (QuotientGroup.mk' C '' S) (haarIsoSet (A ⧸ C)) ∧
      ¬ ∃ (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)),
          IsHaarCosetExtension C t tA ∧ permMapGraph tA (haarGraph A S) = haarGraph A S' := by
  intro A S S' C
  have hS_ne : S.Nonempty := ⟨Multiplicative.ofAdd (0, 1), by decide⟩
  have hS'_ne : S'.Nonempty := ⟨Multiplicative.ofAdd (1, 0), by decide⟩
  have hcheck : ∀ b : ZMod 3, (∀ a : ZMod 3, a + b ≠ 0 ↔ a ≠ 0) ↔ b = 0 := by decide
  have hC_iff (x : A) : x ∈ C ↔ x.toAdd.2 = 0 := by
    change (∀ y : A, (y * x).toAdd.2 ≠ 0 ↔ y.toAdd.2 ≠ 0) ↔ x.toAdd.2 = 0
    rw [← hcheck x.toAdd.2]
    exact ⟨fun h a ↦ h (Multiplicative.ofAdd (0, a)), fun h y ↦ h y.toAdd.2⟩
  have hC'_iff (x : A) : x ∈ cayleyTwinSubgroup A S' ↔ x.toAdd.1 = 0 := by
    change (∀ y : A, (y * x).toAdd.1 ≠ 0 ↔ y.toAdd.1 ≠ 0) ↔ x.toAdd.1 = 0
    rw [← hcheck x.toAdd.1]
    exact ⟨fun h a ↦ h (Multiplicative.ofAdd (a, 0)), fun h y ↦ h y.toAdd.1⟩
  have hcardC : Nat.card C = 3 := by
    let e : C ≃ ZMod 3 :=
      { toFun := fun x ↦ x.1.toAdd.1
        invFun := fun a ↦ ⟨Multiplicative.ofAdd (a, 0), (hC_iff _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective
          (Prod.ext rfl ((hC_iff x).mp hx).symm))
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  have hconn : (haarGraph A S).Connected := by
    have hadj (u₁ u₂ v₁ v₂ : ZMod 3) (h : v₂ - u₂ ≠ 0) :
        (haarGraph A S).Adj (0, Multiplicative.ofAdd (u₁, u₂))
          (1, Multiplicative.ofAdd (v₁, v₂)) := by
      rw [haarGraph_adj_zero_one]; change (-u₂ + v₂) ≠ 0; rwa [add_comm, ← sub_eq_add_neg]
    have hreach (r : ZMod 2 × A) : (haarGraph A S).Reachable (0, 1) r := by
      rcases r with ⟨i, x⟩; rcases hxa : x.toAdd with ⟨a, b⟩
      have hx' : x = Multiplicative.ofAdd (a, b) := by rw [← hxa]; rfl
      subst hx'; rcases zmodTwo_cases i with rfl | rfl <;> fin_cases b
      · exact (hadj 0 0 0 1 (by decide)).reachable.trans
          (hadj a 0 0 1 (by decide)).symm.reachable
      · exact ((hadj 0 0 0 1 (by decide)).reachable.trans
          (hadj 0 2 0 1 (by decide)).symm.reachable).trans
          ((hadj 0 2 0 0 (by decide)).reachable.trans (hadj a 1 0 0 (by decide)).symm.reachable)
      · exact ((hadj 0 0 0 2 (by decide)).reachable.trans
          (hadj 0 1 0 2 (by decide)).symm.reachable).trans
          ((hadj 0 1 0 0 (by decide)).reachable.trans (hadj a 2 0 0 (by decide)).symm.reachable)
      · exact ((hadj 0 0 0 1 (by decide)).reachable.trans
          (hadj 0 2 0 1 (by decide)).symm.reachable).trans (hadj 0 2 a 0 (by decide)).reachable
      · exact (hadj 0 0 a 1 (by decide)).reachable
      · exact (hadj 0 0 a 2 (by decide)).reachable
    exact ⟨fun p q ↦ (hreach p).symm.trans (hreach q)⟩
  have hiso : Nonempty (haarGraph A S ≃g haarGraph A S') := by
    let sw : MulAut A :=
      { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
        invFun := fun x ↦ Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    have hsw : sw '' S = S' := by
      ext x; simp only [Set.mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨sw x, hx, rfl⟩⟩
    refine ⟨(isoPermMapGraph (haarLiftAutHom A sw) (haarGraph A S)).trans ?_⟩
    rw [permMapGraph_haarLiftAut, hsw]
  have hSolQ : IsHaarGraphSolvingSet (A ⧸ C) (QuotientGroup.mk' C '' S) (haarIsoSet (A ⧸ C)) := by
    let φ : A →* Multiplicative (ZMod 3) :=
      { toFun := fun x ↦ Multiplicative.ofAdd x.toAdd.2
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hker : C.map (MulEquiv.refl A : A →* A) = φ.ker := by
      rw [MulEquiv.toMonoidHom_refl, Subgroup.map_id]; ext x
      simp only [hC_iff, MonoidHom.mem_ker, φ, MonoidHom.coe_mk, OneHom.coe_mk]
      exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.ofAdd.injective h⟩
    let eQ : (A ⧸ C) ≃* Multiplicative (ZMod 3) :=
      (QuotientGroup.congr C φ.ker (MulEquiv.refl A) hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ fun z ↦
          ⟨Multiplicative.ofAdd (0, z.toAdd), rfl⟩)
    have hU_eq : QuotientGroup.mk' C '' S = {q : A ⧸ C | q ≠ 1} := by
      ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C q
      simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, hC_iff]
      refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩; rintro ⟨y, hy, hyx⟩ hx0
      have h0 : -y.toAdd.2 + x.toAdd.2 = 0 := (hC_iff (y⁻¹ * x)).mp (QuotientGroup.eq.mp hyx)
      rw [hx0, add_zero, neg_eq_zero] at h0; exact hy h0
    have hcardQ : Nat.card (A ⧸ C) = 3 := by
      rw [Nat.card_congr eQ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hU_eq]
    exact (isHaarGraphSolvingSet_compl_singleton (by rw [hcardQ]; decide)).2
  have hno_ext : ¬ ∃ (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)),
      IsHaarCosetExtension C t tA ∧ permMapGraph tA (haarGraph A S) = haarGraph A S' := by
    rintro ⟨t, tA, hext, hmap⟩
    let Φ : haarGraph A S ≃g haarGraph A S' :=
      { toEquiv := tA, map_rel_iff' := by intro u v; rw [← hmap, permMapGraph_adj_apply] }
    let c₀ : A := Multiplicative.ofAdd (1, 0)
    have hc₀ : c₀ ∈ C := (hC_iff c₀).mpr rfl
    have hnb : (haarGraph A S).neighborSet (0, 1) = (haarGraph A S).neighborSet (0, c₀) :=
      (haarGraph_neighborSet_eq_iff_coset hS_ne (0, 1) (0, c₀)).mpr
        ⟨rfl, ((QuotientGroup.eq_one_iff c₀).mpr hc₀).symm⟩
    have hnb' : (haarGraph A S').neighborSet (tA (0, 1)) =
        (haarGraph A S').neighborSet (tA (0, c₀)) :=
      (graphIso_neighborSet_eq_iff Φ (0, 1) (0, c₀)).mpr hnb
    have hcos_eq := (haarGraph_neighborSet_eq_iff_coset hS'_ne (tA (0, 1)) (tA (0, c₀))).mp hnb'
    have hdiff_C' : (tA (0, 1)).2⁻¹ * (tA (0, c₀)).2 ∈ cayleyTwinSubgroup A S' :=
      QuotientGroup.eq.mp hcos_eq.2
    have hdiff_C : (tA (0, 1)).2⁻¹ * (tA (0, c₀)).2 ∈ C := by
      have h1 := hext 0 1; have h2 := hext 0 c₀
      have hmkc : QuotientGroup.mk' C c₀ = QuotientGroup.mk' C 1 :=
        ((QuotientGroup.eq_one_iff c₀).mpr hc₀).trans (map_one _).symm
      rw [hmkc] at h2; exact QuotientGroup.eq.mp (congrArg Prod.snd (h1.trans h2.symm))
    have hdiff_one : (tA (0, 1)).2⁻¹ * (tA (0, c₀)).2 = 1 :=
      Multiplicative.toAdd.injective (Prod.ext ((hC'_iff _).mp hdiff_C') ((hC_iff _).mp hdiff_C))
    have htA_eq : tA (0, 1) = tA (0, c₀) := Prod.ext hcos_eq.1 (inv_mul_eq_one.mp hdiff_one)
    exact absurd (congrArg (fun x : A ↦ x.toAdd.1) (congrArg Prod.snd (tA.injective htA_eq)))
      (by decide)
  exact ⟨z3sq_elemAbOrCyclic, hconn, hcardC, hiso, hSolQ, hno_ext⟩

end ConnectedCounterexamples

end Papers.arxiv_2411_07652
