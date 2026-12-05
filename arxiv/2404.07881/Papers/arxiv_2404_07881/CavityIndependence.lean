module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.CavityBPAMP

/-!
# Asymptotic Independence of Cavity Messages (`thm:cavity-formal`)

Formalizes Theorem `thm:cavity-formal` (Section 3.5, `results-statement.tex`) of Jones and
Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881`):

- `cavityDiagram_moment_bound`: uniform moment bound for arbitrary `CavityDiagram`s evaluated at
  distinct roots $i \ne j$ under a Wigner matrix.
- `bpMsg_joint_moments_bound`: uniform $O(n^{-1/2})$ joint-moment convergence of incoming belief
  propagation messages $\{m^t_{i \to j} : i \ne j\}$ to independent copies of `bpMsgState f t`.
- `cavity_messages_asymptotically_independent` (`thm:cavity-formal`): for any choice of target
  vertices $j_n \in [n]$, the incoming messages $\{m^t_{i \to j_n} : i \ne j_n\}$ are
  `AsymptoticallyIndependent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 3: Cavity Moment Bounds and Asymptotic Independence (`thm:cavity-formal`) -/

private theorem fin_val_one_of_add_two (k : ℕ) : (1 : Fin (k + 2)).1 = 1 := by
  simp

/-- Moment bound for an arbitrary `CavityDiagram` evaluated at distinct roots $i \ne j$ under a
Wigner matrix (`MomentBounds.lean` analog for cavity diagrams). -/
theorem cavityDiagram_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (α : CavityDiagram) (q : ℕ) {i j : Fin n} (_hij : i ≠ j) :
    |∫ ω, (α.evalCavity (A ω) i j) ^ q ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) *
        (2 : ℝ) ^ (q * α.edgeWeight) *
        ((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) *
        (n : ℝ) ^ ((q : ℝ) / 2 * (α.combExponentCav : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [pow_zero, integral_const, probReal_univ, one_smul, abs_one, zero_mul, Nat.cast_zero,
      zero_div, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound_eq]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  let Emb := { φ : Fin (α.numNonRoot + 2) ↪ Fin n // φ 0 = i ∧ φ 1 = j }
  let E1Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges1.map (Sym2.map (Φ p).1)
  let E2Of (Φ : Fin q → Emb) : Multiset (Sym2 (Fin n)) :=
    ∑ p : Fin q, α.edges2.map (Sym2.map (Φ p).1)
  let term (Φ : Fin q → Emb) (ω : Ω) : ℝ :=
    ((E1Of Φ).map (fun e ↦ sym2Entry (A ω) e)).prod *
    ((E2Of Φ).map (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod
  have hrew_pow : ∀ ω, (α.evalCavity (A ω) i j) ^ q = ∑ Φ : Fin q → Emb, term Φ ω := by
    intro ω
    simp only [CavityDiagram.evalCavity_eq]
    have hcoe : (∑ φ ∈ Finset.univ.filter
        (fun φ : Fin (α.numNonRoot + 2) ↪ Fin n ↦ φ 0 = i ∧ φ 1 = j),
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∑ φ : Emb,
        (α.edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ.1))).prod *
        (α.edges2.map (fun e ↦ sym2Entry (A ω) (e.map φ.1) ^ 2 - (n : ℝ)⁻¹)).prod := by
      rw [← Finset.sum_coe_sort]
      refine Fintype.sum_equiv
        { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
          invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hcoe]
    conv_lhs => rw [← Finset.card_fin q, ← Finset.prod_const (s := (Finset.univ : Finset (Fin q)))]
    change (∏ _ : Fin q, _) = ∑ Φ : Fin q → Emb, term Φ ω
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    dsimp only [term, E1Of, E2Of]
    have hms_map : ∀ (g1 : Fin q → Multiset (Sym2 (Fin n))) (g2 : Sym2 (Fin n) → ℝ),
        ((∑ p : Fin q, g1 p).map g2).prod = ∏ p : Fin q, ((g1 p).map g2).prod := fun g1 g2 ↦ by
      have h : ∀ s : Finset (Fin q),
          ((∑ p ∈ s, g1 p).map g2).prod = ∏ p ∈ s, ((g1 p).map g2).prod := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add,
            Multiset.prod_add, ih]
      exact h Finset.univ
    rw [hms_map, hms_map]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Multiset.map_map]; rfl
    · refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Multiset.map_map]; rfl
  have hint_term : ∀ Φ : Fin q → Emb, Integrable (term Φ) P := fun Φ ↦
    wigner_integrable_multiset_prod hn hA (E1Of Φ) (E2Of Φ)
  simp_rw [hrew_pow]
  rw [integral_finsetSum Finset.univ (fun Φ _ ↦ hint_term Φ)]
  let NZ := Finset.univ.filter (fun Φ : Fin q → Emb ↦ ∫ ω, term Φ ω ∂P ≠ 0)
  have hsum_nz : ∑ Φ : Fin q → Emb, ∫ ω, term Φ ω ∂P = ∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Φ _ hnot ↦ ?_
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  rw [hsum_nz]
  have hterm_le : ∀ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| ≤
      wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
        (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by
    intro Φ _
    have h1 := wigner_integral_mixed_multiset_le hn hA (E1Of Φ) (E2Of Φ)
    have hc1 : (E1Of Φ).card = q * α.edges1.card := by
      dsimp only [E1Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges1.map (Sym2.map (Φ p).1)).card = s.card * α.edges1.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hc2 : (E2Of Φ).card = q * α.edges2.card := by
      dsimp only [E2Of]
      have : ∀ s : Finset (Fin q),
          (∑ p ∈ s, α.edges2.map (Sym2.map (Φ p).1)).card = s.card * α.edges2.card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_map, ih,
            Finset.card_insert_of_notMem ha]; ring
      simp [this Finset.univ]
    have hdeg : (E1Of Φ).card + 2 * (E2Of Φ).card = q * α.edgeWeight := by
      rw [hc1, hc2]; dsimp only [CavityDiagram.edgeWeight_eq]; ring
    have h2le : (2 : ℝ) ^ (E2Of Φ).card ≤ (2 : ℝ) ^ (q * α.edgeWeight) := by
      have : (E2Of Φ).card ≤ q * α.edgeWeight := by
        rw [hc2]; dsimp only [CavityDiagram.edgeWeight_eq]; nlinarith
      exact pow_le_pow_right₀ (by norm_num) this
    rw [hdeg] at h1
    have hexp : -((q * α.edgeWeight : ℕ) : ℝ) / 2 = -(q : ℝ) / 2 * (α.edgeWeight : ℝ) := by
      push_cast; ring
    rw [hexp] at h1
    calc |∫ ω, term Φ ω ∂P|
      _ ≤ 2 ^ (E2Of Φ).card * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := h1
      _ ≤ 2 ^ (q * α.edgeWeight) * wignerMomentBound μ μ₀ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2le (wignerMomentBound_nonneg _ _ _))
            (Real.rpow_nonneg hn_pos.le _)
      _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ)) := by ring
  let M : ℕ := (q * (α.numNonRoot + α.isolatedSetCav.card)) / 2
  have hM_le : M ≤ q * (α.numNonRoot + 2) := by
    have hiso_le : α.isolatedSetCav.card ≤ α.numNonRoot := by
      have hsub : α.isolatedSetCav ⊆
          (Finset.univ.erase (0 : Fin (α.numNonRoot + 2))).erase 1 := fun v hv ↦ by
        have ⟨hv0, hv1, _⟩ := CavityDiagram.mem_isolatedSetCav.mp hv
        exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩⟩
      have h1mem : (1 : Fin (α.numNonRoot + 2)) ∈
          Finset.univ.erase (0 : Fin (α.numNonRoot + 2)) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      calc α.isolatedSetCav.card
          ≤ ((Finset.univ.erase (0 : Fin (α.numNonRoot + 2))).erase 1).card :=
            Finset.card_le_card hsub
        _ = α.numNonRoot := by
            rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin]; omega
    have hmul : q * (α.numNonRoot + α.isolatedSetCav.card) ≤ 2 * (q * (α.numNonRoot + 2)) := by
      nlinarith
    exact (Nat.div_le_div_right hmul).trans_eq (by simp)
  have himg_le : ∀ Φ ∈ NZ,
      (Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧
        ∃ p : Fin q, ∃ u : Fin (α.numNonRoot + 2),
          u ≠ 0 ∧ u ≠ 1 ∧ (Φ p).1 u = x)).card ≤ M := by
    intro Φ hΦ
    have hne0 : ∫ ω, term Φ ω ∂P ≠ 0 := (Finset.mem_filter.mp hΦ).2
    have hedge_ge2 : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → e ∈ E1Of Φ + E2Of Φ →
        2 ≤ (E1Of Φ + E2Of Φ).count e := by
      intro e hnd hmem
      by_contra hlt
      have hcnt1 : (E1Of Φ + E2Of Φ).count e = 1 := by
        have hpos : 0 < (E1Of Φ + E2Of Φ).count e := Multiset.count_pos.mpr hmem
        omega
      rw [Multiset.count_add] at hcnt1
      have hzero : ∫ ω, term Φ ω ∂P = 0 := by
        dsimp only [term]
        exact wigner_integral_multiset_eq_zero_of_lone_edge hn hA (E1Of Φ) (E2Of Φ)
          ⟨e, hnd, by omega⟩
      exact hne0 hzero
    let U := Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧
      ∃ p : Fin q, ∃ u : Fin (α.numNonRoot + 2), u ≠ 0 ∧ u ≠ 1 ∧ (Φ p).1 u = x)
    let NonRoot : Finset (Fin (α.numNonRoot + 2)) := (Finset.univ.erase 0).erase 1
    let Pairs := (Finset.univ : Finset (Fin q)) ×ˢ NonRoot
    have h1mem : (1 : Fin (α.numNonRoot + 2)) ∈ Finset.univ.erase (0 : Fin (α.numNonRoot + 2)) :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    have hPairs_card : Pairs.card = q * α.numNonRoot := by
      rw [Finset.card_product, Finset.card_fin]
      dsimp only [NonRoot]
      rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
      have : α.numNonRoot + 2 - 1 - 1 = α.numNonRoot := by omega
      rw [this]
    let fiber (x : Fin n) := Pairs.filter (fun pu ↦ (Φ pu.1).1 pu.2 = x)
    have hsum_fib : ∑ x ∈ U, (fiber x).card = q * α.numNonRoot := by
      rw [← hPairs_card]
      have hsf := Finset.sum_card_fiberwise_eq_card_filter (s := Pairs) (t := U)
        (g := fun pu ↦ (Φ pu.1).1 pu.2)
      have hall : Pairs.filter (fun pu ↦ (Φ pu.1).1 pu.2 ∈ U) = Pairs := by
        refine Finset.filter_true_of_mem fun ⟨p, u⟩ hpu ↦ ?_
        have hu := (Finset.mem_product.mp hpu).2
        have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, p, u, hu0, hu1, rfl⟩
        · intro hEq; exact hu0 ((Φ p).1.injective (hEq.trans (Φ p).2.1.symm))
        · intro hEq; exact hu1 ((Φ p).1.injective (hEq.trans (Φ p).2.2.symm))
      rw [hall] at hsf
      exact hsf
    let U1 := U.filter (fun x ↦ (fiber x).card = 1)
    let U2 := U.filter (fun x ↦ 2 ≤ (fiber x).card)
    have hU_disj : Disjoint U1 U2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hU_union : U1 ∪ U2 = U := by
      ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      obtain ⟨_, _, p, u, hu0, hu1, hEq⟩ := (Finset.mem_filter.mp hx).2
      have hpos : 0 < (fiber x).card :=
        Finset.card_pos.mpr ⟨(p, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr ⟨hu1, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩⟩⟩, hEq⟩⟩
      rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · exact Or.inl ⟨hx, h1.symm⟩
      · exact Or.inr ⟨hx, h2⟩
    have hU_card : U.card = U1.card + U2.card := by
      rw [← hU_union, Finset.card_union_of_disjoint hU_disj]
    have hU1_le : U1.card ≤ q * α.isolatedSetCav.card := by
      have hcnt_sum : ∀ (s : Finset (Fin q)) (g : Fin q → Multiset (Sym2 (Fin n)))
          (a : Sym2 (Fin n)), (∑ p' ∈ s, g p').count a = ∑ p' ∈ s, (g p').count a := by
        intro s g a
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih => simp [Finset.sum_insert hb, Multiset.count_add, ih]
      have hinj : ∀ x ∈ U1, ∃ pu ∈ (Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSetCav,
          (Φ pu.1).1 pu.2 = x := by
        intro x hx
        have hfib1 : (fiber x).card = 1 := (Finset.mem_filter.mp hx).2
        obtain ⟨⟨p, u⟩, hpu⟩ := Finset.card_eq_one.mp hfib1
        have hmem_f : (p, u) ∈ fiber x := hpu ▸ Finset.mem_singleton_self (p, u)
        have hpu_p : (p, u) ∈ Pairs := (Finset.mem_filter.mp hmem_f).1
        have hEqx : (Φ p).1 u = x := (Finset.mem_filter.mp hmem_f).2
        have hu_nr := (Finset.mem_product.mp hpu_p).2
        have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu_nr).1
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_nr).2).1
        have hx_ne : x ≠ i ∧ x ≠ j := by
          have hxu := (Finset.mem_filter.mp hx).1
          exact ⟨(Finset.mem_filter.mp hxu).2.1, (Finset.mem_filter.mp hxu).2.2.1⟩
        have hu_iso : u ∈ α.isolatedSetCav := by
          refine CavityDiagram.mem_isolatedSetCav.mpr ⟨hu0, hu1, fun e he hu_mem ↦ ?_⟩
          by_cases hd : e.IsDiag
          · exact Or.inl hd
          · right
            have hmap_nd : ¬(e.map (Φ p).1).IsDiag := by
              induction e using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
              exact fun h ↦ hd ((Φ p).1.injective h)
            have hsum_eq : E1Of Φ + E2Of Φ =
                ∑ p' : Fin q, α.allEdges.map (Sym2.map (Φ p').1) := by
              dsimp only [E1Of, E2Of, CavityDiagram.allEdges_eq]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p' _ ↦ (Multiset.map_add _ _ _).symm
            have hmap_mem : e.map (Φ p).1 ∈ E1Of Φ + E2Of Φ := by
              rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
              exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he))
            have hcnt2 := hedge_ge2 (e.map (Φ p).1) hmap_nd hmap_mem
            rw [hsum_eq, hcnt_sum] at hcnt2
            have hother0 : ∀ p' : Fin q, p' ≠ p →
                Multiset.count (e.map (Φ p).1) (α.allEdges.map (Sym2.map (Φ p').1)) = 0 := by
              intro p' hp'
              rw [Multiset.count_eq_zero]
              intro hm
              obtain ⟨e', _, he'⟩ := Multiset.mem_map.mp hm
              have hx_in : x ∈ e'.map (Φ p').1 := by
                rw [he']; exact Sym2.mem_map.mpr ⟨u, hu_mem, hEqx⟩
              obtain ⟨u', _, hu'x⟩ := Sym2.mem_map.mp hx_in
              have hu'0 : u' ≠ 0 := fun h ↦ hx_ne.1 (hu'x.symm.trans (h ▸ (Φ p').2.1))
              have hu'1 : u' ≠ 1 := fun h ↦ hx_ne.2 (hu'x.symm.trans (h ▸ (Φ p').2.2))
              have hmem' : (p', u') ∈ fiber x := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_erase.mpr ⟨hu'1, Finset.mem_erase.mpr ⟨hu'0, Finset.mem_univ _⟩⟩⟩,
                  hu'x⟩
              rw [hpu, Finset.mem_singleton] at hmem'
              exact hp' (congrArg Prod.fst hmem')
            rw [Finset.sum_eq_single p (fun p' _ hp' ↦ hother0 p' hp')
              (fun h ↦ absurd (Finset.mem_univ p) h)] at hcnt2
            rwa [Multiset.count_map_eq_count' _ _ (Sym2.map.injective (Φ p).1.injective)] at hcnt2
        exact ⟨(p, u), Finset.mem_product.mpr ⟨Finset.mem_univ p, hu_iso⟩, hEqx⟩
      have hsub : U1 ⊆ ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSetCav).image
          (fun pu ↦ (Φ pu.1).1 pu.2) := fun x hx ↦ by
        obtain ⟨pu, hpu, hEq⟩ := hinj x hx
        exact Finset.mem_image.mpr ⟨pu, hpu, hEq⟩
      calc U1.card
          ≤ (((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSetCav).image
              (fun pu ↦ (Φ pu.1).1 pu.2)).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Fin q)) ×ˢ α.isolatedSetCav).card := Finset.card_image_le
        _ = q * α.isolatedSetCav.card := by rw [Finset.card_product, Finset.card_fin]
    have h2U : U1.card + 2 * U2.card ≤ q * α.numNonRoot := by
      have h1 : ∑ x ∈ U1, (fiber x).card = U1.card := by
        calc ∑ x ∈ U1, (fiber x).card = ∑ _x ∈ U1, 1 :=
              Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = U1.card := by simp
      have h2 : 2 * U2.card ≤ ∑ x ∈ U2, (fiber x).card := by
        calc 2 * U2.card = ∑ _x ∈ U2, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ U2, (fiber x).card :=
              Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [← hsum_fib, ← hU_union, Finset.sum_union hU_disj, h1]
      omega
    have hU_card : U.card = U1.card + U2.card := by
      rw [← hU_union, Finset.card_union_of_disjoint hU_disj]
    have hmul_add : q * (α.numNonRoot + α.isolatedSetCav.card) =
        q * α.numNonRoot + q * α.isolatedSetCav.card := Nat.mul_add _ _ _
    change U.card ≤ M
    dsimp only [M]
    omega
  -- Bound NZ.card by grouping by distinct non-root image count k ≤ M
  have hNZ_card : (NZ.card : ℝ) ≤
      ((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) * (n : ℝ) ^ M := by
    let NonRoot : Finset (Fin (α.numNonRoot + 2)) := (Finset.univ.erase 0).erase 1
    let N := q * α.numNonRoot
    let K := q * (α.numNonRoot + 2)
    have hK_ge : M + 2 ≤ K := by
      have h1 : α.isolatedSetCav.card ≤ α.numNonRoot := by
        have hsub : α.isolatedSetCav ⊆ NonRoot := fun v hv ↦ by
          have ⟨hv0, hv1, _⟩ := CavityDiagram.mem_isolatedSetCav.mp hv
          exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩⟩
        have h1mem : (1 : Fin (α.numNonRoot + 2)) ∈
            Finset.univ.erase (0 : Fin (α.numNonRoot + 2)) :=
          Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
        calc α.isolatedSetCav.card ≤ NonRoot.card := Finset.card_le_card hsub
          _ = α.numNonRoot := by
              dsimp only [NonRoot]
              rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_fin]; omega
      have h2 : M ≤ q * α.numNonRoot := by
        dsimp only [M]
        have hmul : q * (α.numNonRoot + α.isolatedSetCav.card) ≤ 2 * (q * α.numNonRoot) := by
          nlinarith
        exact (Nat.div_le_div_right hmul).trans_eq (Nat.mul_div_right _ (by omega))
      dsimp only [K]; nlinarith
    -- Every Φ ∈ NZ is determined by a tuple of M vertices (with repetition allowed, padded with i)
    -- plus a map Fin q × NonRoot → Fin M
    let UOf (Φ : Fin q → Emb) : Finset (Fin n) :=
      Finset.univ.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧
        ∃ p : Fin q, ∃ u : Fin (α.numNonRoot + 2), u ≠ 0 ∧ u ≠ 1 ∧ (Φ p).1 u = x)
    let tup (Φ : Fin q → Emb) : Fin M → Fin n := fun r ↦
      if hr : r.1 < (UOf Φ).card then ((UOf Φ).orderEmbOfFin rfl) ⟨r.1, hr⟩ else i
    let idx (Φ : Fin q → Emb) : Fin q × Fin α.numNonRoot → Fin (M + 1) := fun pv ↦
      let x := (Φ pv.1).1 ⟨pv.2.1 + 2, by omega⟩
      if hx : x ∈ UOf Φ then
        let k := ((UOf Φ).orderIsoOfFin rfl).symm ⟨x, hx⟩
        if hk : k.1 < M then ⟨k.1, by omega⟩ else ⟨M, by omega⟩
      else ⟨M, by omega⟩
    have hinj_pair : Set.InjOn (fun Φ ↦ (tup Φ, idx Φ)) (NZ : Set (Fin q → Emb)) := by
      intro Φ₁ h₁ Φ₂ h₂ hEq
      have htup := congrArg Prod.fst hEq
      have hidx := congrArg Prod.snd hEq
      funext p
      apply Subtype.ext
      ext u
      by_cases hu0 : u.1 = 0
      · have hu : u = 0 := Fin.ext hu0; subst hu; rw [(Φ₁ p).2.1, (Φ₂ p).2.1]
      · by_cases hu1 : u.1 = 1
        · have hu : u = 1 := Fin.ext (hu1.trans (fin_val_one_of_add_two _).symm)
          subst hu; rw [(Φ₁ p).2.2, (Φ₂ p).2.2]
        · let v : Fin α.numNonRoot := ⟨u.1 - 2, by omega⟩
          have hu_eq : (⟨v.1 + 2, by omega⟩ : Fin (α.numNonRoot + 2)) = u :=
            Fin.ext (by dsimp only [v]; omega)
          have hu0' : u ≠ 0 := fun h ↦ hu0 (congrArg Fin.val h)
          have hu1' : u ≠ 1 := fun h ↦ hu1 (by rw [congrArg Fin.val h, fin_val_one_of_add_two])
          have hmem1 : (Φ₁ p).1 u ∈ UOf Φ₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h ↦ hu0' ((Φ₁ p).1.injective (h.trans (Φ₁ p).2.1.symm)),
              fun h ↦ hu1' ((Φ₁ p).1.injective (h.trans (Φ₁ p).2.2.symm)),
              p, u, hu0', hu1', rfl⟩
          have hmem2 : (Φ₂ p).1 u ∈ UOf Φ₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h ↦ hu0' ((Φ₂ p).1.injective (h.trans (Φ₂ p).2.1.symm)),
              fun h ↦ hu1' ((Φ₂ p).1.injective (h.trans (Φ₂ p).2.2.symm)),
              p, u, hu0', hu1', rfl⟩
          have hcard1 : (UOf Φ₁).card ≤ M := himg_le Φ₁ h₁
          have hcard2 : (UOf Φ₂).card ≤ M := himg_le Φ₂ h₂
          have hidx_v := congrFun hidx (p, v)
          dsimp only [idx] at hidx_v
          simp only [hu_eq] at hidx_v
          rw [dite_eq_left hmem1, dite_eq_left hmem2] at hidx_v
          let k₁ := ((UOf Φ₁).orderIsoOfFin rfl).symm ⟨(Φ₁ p).1 u, hmem1⟩
          let k₂ := ((UOf Φ₂).orderIsoOfFin rfl).symm ⟨(Φ₂ p).1 u, hmem2⟩
          have hk1 : k₁.1 < M := lt_of_lt_of_le k₁.isLt hcard1
          have hk2 : k₂.1 < M := lt_of_lt_of_le k₂.isLt hcard2
          change (if hk : k₁.1 < M then (⟨k₁.1, by omega⟩ : Fin (M + 1)) else ⟨M, by omega⟩) =
              (if hk : k₂.1 < M then (⟨k₂.1, by omega⟩ : Fin (M + 1))
                else ⟨M, by omega⟩) at hidx_v
          rw [dite_eq_left hk1, dite_eq_left hk2] at hidx_v
          have hk_eq : k₁.1 = k₂.1 := Fin.mk.inj hidx_v
          have htup_k := congrFun htup ⟨k₁.1, hk1⟩
          dsimp only [tup] at htup_k
          have h1lt : k₁.1 < (UOf Φ₁).card := k₁.isLt
          have h2lt : k₁.1 < (UOf Φ₂).card := hk_eq ▸ k₂.isLt
          rw [dite_eq_left h1lt, dite_eq_left h2lt] at htup_k
          have h1eq : ((UOf Φ₁).orderEmbOfFin rfl) ⟨k₁.1, h1lt⟩ = (Φ₁ p).1 u := by
            have := ((UOf Φ₁).orderIsoOfFin rfl).apply_symm_apply ⟨(Φ₁ p).1 u, hmem1⟩
            exact congrArg Subtype.val this
          have h2eq : ((UOf Φ₂).orderEmbOfFin rfl) ⟨k₁.1, h2lt⟩ = (Φ₂ p).1 u := by
            have hk2' : (⟨k₁.1, h2lt⟩ : Fin (UOf Φ₂).card) = k₂ := Fin.ext hk_eq
            rw [hk2']
            have := ((UOf Φ₂).orderIsoOfFin rfl).apply_symm_apply ⟨(Φ₂ p).1 u, hmem2⟩
            exact congrArg Subtype.val this
          rw [h1eq, h2eq] at htup_k
          exact congrArg Fin.val htup_k
    have hcard_le : NZ.card ≤ n ^ M * (M + 1) ^ (q * α.numNonRoot) := by
      have h1 := Finset.card_le_card_of_injOn (fun Φ ↦ (tup Φ, idx Φ))
        (fun _ _ ↦ Finset.mem_univ _) hinj_pair
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at h1
      exact h1
    have hpow_le : ((M + 1) ^ (q * α.numNonRoot) : ℕ) ≤ K ^ K := by
      have hbase : M + 1 ≤ K := by omega
      have hexp : q * α.numNonRoot ≤ K := by dsimp only [K]; nlinarith
      calc (M + 1) ^ (q * α.numNonRoot) ≤ K ^ (q * α.numNonRoot) :=
            Nat.pow_le_pow_left hbase _
        _ ≤ K ^ K := Nat.pow_le_pow_right (by omega) hexp
    have hreal : (NZ.card : ℝ) ≤ (n : ℝ) ^ M * (K : ℝ) ^ K := by
      have hnat : NZ.card ≤ n ^ M * K ^ K := hcard_le.trans (Nat.mul_le_mul_left _ hpow_le)
      exact_mod_cast hnat
    linarith
  have hM_rpow : (n : ℝ) ^ M ≤
      (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSetCav.card : ℝ))) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
    have hdiv : (M : ℝ) ≤ ((q * (α.numNonRoot + α.isolatedSetCav.card) : ℕ) : ℝ) / 2 := by
      have : 2 * M ≤ q * (α.numNonRoot + α.isolatedSetCav.card) := Nat.mul_div_le _ 2
      have : (2 : ℝ) * (M : ℝ) ≤ ((q * (α.numNonRoot + α.isolatedSetCav.card) : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    push_cast at hdiv; linarith
  calc |∑ Φ ∈ NZ, ∫ ω, term Φ ω ∂P|
      ≤ ∑ Φ ∈ NZ, |∫ ω, term Φ ω ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Φ ∈ NZ, (wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
          (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = (NZ.card : ℝ) * (wignerMomentBound μ μ₀ (q * α.edgeWeight) *
          (2 : ℝ) ^ (q * α.edgeWeight) * (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by
        simp [nsmul_eq_mul]
    _ ≤ (((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) * (n : ℝ) ^ M) *
          (wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by
        refine mul_le_mul_of_nonneg_right hNZ_card ?_
        have := wignerMomentBound_nonneg μ μ₀ (q * α.edgeWeight); positivity
    _ ≤ (((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) *
          (n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSetCav.card : ℝ)))) *
          (wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by
        have := wignerMomentBound_nonneg μ μ₀ (q * α.edgeWeight)
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_rpow (by positivity)) (by positivity)
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) *
          ((n : ℝ) ^ ((q : ℝ) / 2 * ((α.numNonRoot : ℝ) + (α.isolatedSetCav.card : ℝ))) *
            (n : ℝ) ^ (-(q : ℝ) / 2 * (α.edgeWeight : ℝ))) := by ring
    _ = wignerMomentBound μ μ₀ (q * α.edgeWeight) * (2 : ℝ) ^ (q * α.edgeWeight) *
          ((q * (α.numNonRoot + 2) : ℕ) : ℝ) ^ (q * (α.numNonRoot + 2)) *
          (n : ℝ) ^ ((q : ℝ) / 2 * (α.combExponentCav : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        dsimp only [CavityDiagram.combExponentCav_eq]
        push_cast; ring

private theorem wigner_integrable_prod_cavity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n k : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A)
    (α : Fin k → CavityDiagram) (i j : Fin k → Fin n) :
    Integrable (fun ω ↦ ∏ r : Fin k, (α r).evalCavity (A ω) (i r) (j r)) P := by
  classical
  have : IsProbabilityMeasure P := hA.1
  let Fc (r : Fin k) :=
    { φ : Fin ((α r).numNonRoot + 2) ↪ Fin n // φ 0 = i r ∧ φ 1 = j r }
  have hexp : (fun ω ↦ ∏ r : Fin k, (α r).evalCavity (A ω) (i r) (j r)) =
      fun ω ↦ ∑ Φ : ∀ r : Fin k, Fc r,
        ((∑ r : Fin k, (α r).edges1.map (Sym2.map (Φ r).1)).map
            (fun e ↦ sym2Entry (A ω) e)).prod *
        ((∑ r : Fin k, (α r).edges2.map (Sym2.map (Φ r).1)).map
            (fun e ↦ sym2Entry (A ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
    funext ω
    simp only [CavityDiagram.evalCavity_eq]
    have hsub : ∀ r : Fin k,
        (∑ φ ∈ Finset.univ.filter
            (fun φ : Fin ((α r).numNonRoot + 2) ↪ Fin n ↦ φ 0 = i r ∧ φ 1 = j r),
          ((α r).edges1.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e))).prod *
          ((α r).edges2.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ e) ^ 2 - (n : ℝ)⁻¹)).prod) =
        ∑ φ : Fc r,
          ((α r).edges1.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ.1 e))).prod *
          ((α r).edges2.map (fun e ↦ sym2Entry (A ω) (Sym2.map φ.1 e) ^ 2 - (n : ℝ)⁻¹)).prod :=
      fun r ↦ Finset.sum_subtype _ (fun _ ↦ by simp) _
    simp_rw [hsub]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    have hm_prod : ∀ (s : Finset (Fin k)) (g1 : Fin k → Multiset (Sym2 (Fin n)))
        (g2 : Sym2 (Fin n) → ℝ),
        ((∑ x ∈ s, g1 x).map g2).prod = ∏ x ∈ s, ((g1 x).map g2).prod := by
      intro s g1 g2
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hx, ih]
    rw [hm_prod, hm_prod, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Multiset.map_map]; rfl
    · refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Multiset.map_map]; rfl
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun Φ _ ↦ ?_
  exact wigner_integrable_multiset_prod hn hA _ _

private theorem wigner_integrable_prod_cavity_linearComb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {n m : ℕ} (hn : 0 < n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerMatrix P μ μ₀ n A)
    (L : Fin m → List (ℝ × CavityDiagram)) (i j : Fin m → Fin n) :
    Integrable (fun ω ↦ ∏ r : Fin m,
      ((L r).map (fun t ↦ t.1 * t.2.evalCavity (A ω) (i r) (j r))).sum) P := by
  classical
  have : IsProbabilityMeasure P := hA.1
  let Ix := ∀ r : Fin m, Fin (L r).length
  have hexp : (fun ω ↦ ∏ r : Fin m,
      ((L r).map (fun t ↦ t.1 * t.2.evalCavity (A ω) (i r) (j r))).sum) =
      fun ω ↦ ∑ p : Ix,
        (∏ r : Fin m, ((L r).get (p r)).1) *
        ∏ r : Fin m, ((L r).get (p r)).2.evalCavity (A ω) (i r) (j r) := by
    funext ω
    have hsum_get : ∀ r : Fin m,
        ((L r).map (fun t ↦ t.1 * t.2.evalCavity (A ω) (i r) (j r))).sum =
        ∑ idx : Fin (L r).length,
          ((L r).get idx).1 * ((L r).get idx).2.evalCavity (A ω) (i r) (j r) := fun r ↦ by
      conv_lhs => rw [← List.ofFn_get (L r), List.map_ofFn]
      rw [List.sum_ofFn]; rfl
    simp_rw [hsum_get]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_mul_distrib
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
  exact (wigner_integrable_prod_cavity hn hA (fun r ↦ ((L r).get (p r)).2) i j).const_mul _

private theorem addRootEdge_combExponentCav_le (α : CavityDiagram) :
    (CavityDiagram.addRootEdge α).combExponentCav ≤ α.combExponentCav - 1 := by
  classical
  rcases α with ⟨k, e1, e2, hno⟩
  have hsub : (CavityDiagram.addRootEdge ⟨k, e1, e2, hno⟩).isolatedSetCav ⊆
      (⟨k, e1, e2, hno⟩ : CavityDiagram).isolatedSetCav := by
    intro w hw
    have ⟨hw0, hw1, hwall⟩ := CavityDiagram.mem_isolatedSetCav.mp hw
    refine CavityDiagram.mem_isolatedSetCav.mpr ⟨hw0, hw1, fun e he hmem ↦ ?_⟩
    have he' : e ∈ (CavityDiagram.addRootEdge ⟨k, e1, e2, hno⟩).allEdges := by
      change e ∈ s((0 : Fin (k + 2)), 1) ::ₘ e1 + e2
      rw [Multiset.cons_add]; exact Multiset.mem_cons_of_mem he
    rcases hwall e he' hmem with hd | hc
    · exact Or.inl hd
    · right
      have hne : e ≠ s((0 : Fin (k + 2)), 1) := by
        intro hEq
        have hmem' : (w : Fin (k + 2)) ∈ s((0 : Fin (k + 2)), 1) := by
          rw [← hEq]; exact hmem
        exact (Sym2.mem_iff.mp hmem').elim hw0 hw1
      change 2 ≤ (s((0 : Fin (k + 2)), 1) ::ₘ e1 + e2).count e at hc
      rw [Multiset.cons_add, Multiset.count_cons_of_ne hne] at hc
      exact hc
  have hiso : (CavityDiagram.addRootEdge ⟨k, e1, e2, hno⟩).isolatedSetCav.card ≤
      (⟨k, e1, e2, hno⟩ : CavityDiagram).isolatedSetCav.card := Finset.card_le_card hsub
  change (k : ℤ) - (((s((0 : Fin (k + 2)), 1) ::ₘ e1).card + 2 * e2.card : ℕ) : ℤ) +
      ((CavityDiagram.addRootEdge ⟨k, e1, e2, hno⟩).isolatedSetCav.card : ℤ) ≤
    (k : ℤ) - ((e1.card + 2 * e2.card : ℕ) : ℤ) +
      ((⟨k, e1, e2, hno⟩ : CavityDiagram).isolatedSetCav.card : ℤ) - 1
  rw [Multiset.card_cons]
  have hiso_z : ((CavityDiagram.addRootEdge ⟨k, e1, e2, hno⟩).isolatedSetCav.card : ℤ) ≤
      ((⟨k, e1, e2, hno⟩ : CavityDiagram).isolatedSetCav.card : ℤ) := Int.ofNat_le.mpr hiso
  omega

private theorem cavityDiagram_list_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (g : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ)
    (L : List ((ℕ → ℝ) × CavityDiagram)) (δ : ℕ)
    (hL : ∀ u ∈ L, ∃ m : ℕ, CoeffDecayHalf u.1 m ∧ u.2.combExponentCav ≤ (m : ℤ) - (δ : ℤ))
    (hLeq : ∀ (n : ℕ), 0 < n → ∀ (M : Matrix (Fin n) (Fin n) ℝ), (∀ u v, M u v = M v u) →
      ∀ i j : Fin n, i ≠ j → g n M i j = (L.map fun u ↦ u.1 n * u.2.evalCavity M i j).sum)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i j : Fin n, i ≠ j →
      ∫ ω, g n (A n ω) i j ^ (2 * r) ∂P ≤ C * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)) := by
  classical
  have hterm : ∀ k : Fin L.length, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i j : Fin n, i ≠ j →
      ∫ ω, ((L.get k).1 n * (L.get k).2.evalCavity (A n ω) i j) ^ (2 * r) ∂P ≤
        Ck * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)) := by
    intro k
    obtain ⟨m, ⟨Ca, hCa_nn, hCa⟩, hexp⟩ := hL (L.get k) (List.get_mem L k)
    let u := L.get k
    let B : ℝ := wignerMomentBound μ μ₀ ((2 * r) * u.2.edgeWeight) *
      (2 : ℝ) ^ ((2 * r) * u.2.edgeWeight) *
      (((2 * r) * (u.2.numNonRoot + 2) : ℕ) : ℝ) ^ ((2 * r) * (u.2.numNonRoot + 2))
    have hB_nn : 0 ≤ B := by
      have := wignerMomentBound_nonneg μ μ₀ ((2 * r) * u.2.edgeWeight); positivity
    refine ⟨Ca ^ (2 * r) * B, by positivity, fun n hn i j hij ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hmom := cavityDiagram_moment_bound hn (hA n) u.2 (2 * r) hij
    have hnn_int : 0 ≤ ∫ ω, u.2.evalCavity (A n ω) i j ^ (2 * r) ∂P :=
      integral_nonneg fun ω ↦ (Even.mul_right even_two r).pow_nonneg _
    rw [abs_of_nonneg hnn_int] at hmom
    have ha_pow : (u.1 n) ^ (2 * r) ≤ Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) := by
      calc (u.1 n) ^ (2 * r) = |u.1 n| ^ (2 * r) := by
            rw [← abs_pow, abs_of_nonneg ((Even.mul_right even_two r).pow_nonneg _)]
        _ ≤ (Ca * (n : ℝ) ^ (-(m : ℝ) / 2)) ^ (2 * r) :=
            pow_le_pow_left₀ (abs_nonneg _) (hCa n hn) _
        _ = Ca ^ (2 * r) * ((n : ℝ) ^ (-(m : ℝ) / 2)) ^ (2 * r) := mul_pow _ _ _
        _ = Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; push_cast; ring
    have hexp_le : -(r : ℝ) * (m : ℝ) + ((2 * r : ℕ) : ℝ) / 2 * (u.2.combExponentCav : ℝ) ≤
        -(r : ℝ) * (δ : ℝ) := by
      have hce : (u.2.combExponentCav : ℝ) ≤ (m : ℝ) - (δ : ℝ) := by exact_mod_cast hexp
      push_cast; nlinarith
    have hmul_pow : (fun ω ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)) =
        fun ω ↦ (u.1 n) ^ (2 * r) * u.2.evalCavity (A n ω) i j ^ (2 * r) := by
      funext ω; rw [mul_pow]
    rw [hmul_pow, integral_const_mul]
    calc (u.1 n) ^ (2 * r) * ∫ ω, u.2.evalCavity (A n ω) i j ^ (2 * r) ∂P
        ≤ (Ca ^ (2 * r) * (n : ℝ) ^ (-(r : ℝ) * (m : ℝ))) *
            (B * (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * (u.2.combExponentCav : ℝ))) :=
          mul_le_mul ha_pow hmom hnn_int (by positivity)
      _ = (Ca ^ (2 * r) * B) *
            ((n : ℝ) ^ (-(r : ℝ) * (m : ℝ)) *
              (n : ℝ) ^ (((2 * r : ℕ) : ℝ) / 2 * (u.2.combExponentCav : ℝ))) := by ring
      _ = (Ca ^ (2 * r) * B) *
            (n : ℝ) ^ (-(r : ℝ) * (m : ℝ) +
              ((2 * r : ℕ) : ℝ) / 2 * (u.2.combExponentCav : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
      _ ≤ (Ca ^ (2 * r) * B) * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (by positivity)
  choose Ck hCk_nn hCk using hterm
  let C_tot : ℝ := (L.length : ℝ) ^ (2 * r) * ∑ k : Fin L.length, Ck k
  refine ⟨C_tot, mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hCk_nn k),
    fun n hn i j hij ↦ ?_⟩
  have hsym : ∀ ω u v, A n ω u v = A n ω v u := (hA n).2.2.2.2.2.1
  have hpw : ∀ ω, g n (A n ω) i j ^ (2 * r) ≤
      (L.length : ℝ) ^ (2 * r) *
        (L.map fun u ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)).sum := by
    intro ω
    rw [hLeq n hn (A n ω) (hsym ω) i j hij]
    have habs := abs_list_sum_pow_le (L.map fun u ↦ u.1 n * u.2.evalCavity (A n ω) i j)
      (2 * r) (by omega)
    rw [List.length_map, ← abs_pow,
      abs_of_nonneg ((Even.mul_right even_two r).pow_nonneg _)] at habs
    refine habs.trans_eq ?_
    congr 1; rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u _ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← abs_pow, abs_of_nonneg ((Even.mul_right even_two r).pow_nonneg _)]
  have hint_lhs : Integrable (fun ω ↦ g n (A n ω) i j ^ (2 * r)) P := by
    have heq_f : (fun ω ↦ g n (A n ω) i j ^ (2 * r)) =
        fun ω ↦ ∏ _ : Fin (2 * r), (L.map fun u ↦ u.1 n * u.2.evalCavity (A n ω) i j).sum := by
      funext ω; rw [hLeq n hn (A n ω) (hsym ω) i j hij, Finset.prod_const, Finset.card_fin]
    rw [heq_f]
    simpa [List.map_map, Function.comp_def] using
      wigner_integrable_prod_cavity_linearComb hn (hA n)
        (fun _ : Fin (2 * r) ↦ L.map fun u ↦ (u.1 n, u.2)) (fun _ ↦ i) (fun _ ↦ j)
  have hint_each : ∀ u ∈ L,
      Integrable (fun ω ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)) P := fun u _ ↦ by
    have heq_u : (fun ω ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)) =
        fun ω ↦ (u.1 n) ^ (2 * r) * ∏ _ : Fin (2 * r), u.2.evalCavity (A n ω) i j := by
      funext ω; rw [mul_pow, Finset.prod_const, Finset.card_fin]
    rw [heq_u]
    exact (wigner_integrable_prod_cavity hn (hA n) (fun _ ↦ u.2) (fun _ ↦ i)
      (fun _ ↦ j)).const_mul _
  have hint_rhs : Integrable (fun ω ↦ (L.length : ℝ) ^ (2 * r) *
      (L.map fun u ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)).sum) P := by
    refine Integrable.const_mul ?_ _
    have hlist : ∀ l : List ((ℕ → ℝ) × CavityDiagram),
        (∀ u ∈ l, Integrable (fun ω ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)) P) →
        Integrable (fun ω ↦
          (l.map fun u ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)).sum) P := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        exact (hl a List.mem_cons_self).add (ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu))
    exact hlist L hint_each
  have hle_int := integral_mono hint_lhs hint_rhs hpw
  rw [integral_const_mul] at hle_int
  have hsum_bd : ∫ ω, (L.map fun u ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)).sum ∂P ≤
      (∑ k : Fin L.length, Ck k) * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)) := by
    have h := list_integral_sum_le
      (L.map fun u ↦ fun ω ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r))
      (List.ofFn fun k : Fin L.length ↦ Ck k * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)))
      (by simp)
      (fun g hg ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg; exact hint_each u hu)
      (fun k ↦ by
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, Fin.val_cast]
        exact hCk ⟨k.1, by simpa using k.isLt⟩ n hn i j hij)
    simp only [List.map_map, Function.comp_def, List.sum_ofFn, ← Finset.sum_mul] at h
    exact h
  calc ∫ ω, g n (A n ω) i j ^ (2 * r) ∂P
      ≤ (L.length : ℝ) ^ (2 * r) *
          ∫ ω, (L.map fun u ↦ (u.1 n * u.2.evalCavity (A n ω) i j) ^ (2 * r)).sum ∂P := hle_int
    _ ≤ (L.length : ℝ) ^ (2 * r) *
          ((∑ k : Fin L.length, Ck k) * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C_tot * (n : ℝ) ^ (-(r : ℝ) * (δ : ℝ)) := by dsimp only [C_tot]; ring

private theorem bpMsg_sub_evalW_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i j : Fin n, i ≠ j →
      ∫ ω, (bpMsg f t n (A n ω) i j -
        MvPolynomial.aeval (fun s : Fin (t + 1) ↦ bpW f s.1 n (A n ω) i) (f t)) ^ (2 * r) ∂P ≤
        C * (n : ℝ) ^ (-(r : ℝ)) := by
  classical
  have hdecomp : ∃ L : List ((ℕ → ℝ) × CavityDiagram),
      (∀ u ∈ L, ∃ m : ℕ, CoeffDecayHalf u.1 m ∧ u.2.combExponentCav ≤ (m : ℤ) - (1 : ℕ)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (M : Matrix (Fin n) (Fin n) ℝ), (∀ u v, M u v = M v u) →
        ∀ i j : Fin n, i ≠ j →
          bpMsg f t n M i j -
            MvPolynomial.aeval (fun s : Fin (t + 1) ↦ bpW f s.1 n M i) (f t) =
            (L.map fun u ↦ u.1 n * u.2.evalCavity M i j).sum := by
    cases t with
    | zero =>
      refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ M _ i j hij ↦ ?_⟩
      simp only [List.map_nil, List.sum_nil]
      rw [bpMsg_zero, ite_eq_right hij]
      have harg : (fun s : Fin 1 ↦ bpW f s.1 n M i) = fun _ ↦ (1 : ℝ) := by
        funext s; rw [Fin.val_eq_zero s]; rfl
      rw [harg, sub_self]
    | succ t =>
      obtain ⟨S, hS⟩ := mvPolynomial_taylor_zero_order (f (t + 1))
      let u (s : Fin (t + 2)) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
        bpW f s.1 n M i
      let d (s : Fin (t + 2)) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
        if s.1 = 0 then 0 else bpMsg f (s.1 - 1) n M j i
      have hu : ∀ s, IsOrderAtMostOneCavityExpr (u s) := fun s ↦
        (IsStrongOrderOneCavityExpr.ofVectorExpr (bpW_isOrderAtMostOne f s.1)).to_orderAtMostOne
      have hd : ∀ s, IsOrderAtMostOneCavityExpr (d s) := fun s ↦ by
        dsimp only [d]
        by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceIte]; exact isOrderAtMostOneCavityExpr_const 0
        · simp only [hs0, ↓reduceIte]
          exact (bpMsg_isStrongOrderOne f (s.1 - 1)).swapRoots.to_orderAtMostOne
      let rem (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
        (S.map fun p ↦ M i j ^ p.1 *
          MvPolynomial.aeval (Sum.elim (fun s ↦ u s n M i j) (fun s ↦ d s n M i j)) p.2).sum
      have hrem : IsOrderAtMostOneCavityExpr rem := by
        have hlist : ∀ x ∈ (S.map fun p ↦ fun n M i j ↦ M i j ^ p.1 *
              MvPolynomial.aeval (Sum.elim (fun s ↦ u s n M i j) (fun s ↦ d s n M i j)) p.2),
            IsOrderAtMostOneCavityExpr x := by
          intro x hx
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          refine isOrderAtMostOneCavityExpr_mul_Aij_pow p.1 ?_
          have hsum_arg : ∀ z : Fin (t + 2) ⊕ Fin (t + 2),
              IsOrderAtMostOneCavityExpr (Sum.elim u d z) := fun z ↦ by
            cases z with
            | inl s => exact hu s
            | inr s => exact hd s
          have hpoly := isOrderAtMostOneCavityExpr_mvPolynomial p.2 hsum_arg
          have heq_fn :
              (fun n M i j ↦ MvPolynomial.aeval (fun z ↦ Sum.elim u d z n M i j) p.2) =
              fun n M i j ↦ MvPolynomial.aeval
                (Sum.elim (fun s ↦ u s n M i j) (fun s ↦ d s n M i j)) p.2 := by
            funext n M i j
            exact congrArg (fun g ↦ MvPolynomial.aeval g p.2) (funext fun z ↦ by cases z <;> rfl)
          rwa [heq_fn] at hpoly
        have hsum := isOrderAtMostOneCavityExpr_list_sum hlist
        have heq_rem : (fun n M i j ↦ ((S.map fun p ↦ fun n M i j ↦ M i j ^ p.1 *
            MvPolynomial.aeval (Sum.elim (fun s ↦ u s n M i j) (fun s ↦ d s n M i j)) p.2).map
              fun x ↦ x n M i j).sum) = rem := by
          funext n M i j; simp only [rem, List.map_map]; rfl
        rwa [heq_rem] at hsum
      obtain ⟨L, hL, hLeq⟩ := hrem
      refine ⟨L.map fun p ↦ (p.1, CavityDiagram.addRootEdge p.2), ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨m, hdec, hce⟩ := hL q hq
        exact ⟨m, hdec, (addRootEdge_combExponentCav_le q.2).trans (by omega)⟩
      · intro n hn M hM i j hij
        have harg : (fun s : Fin (t + 2) ↦
            if s.1 = 0 then (1 : ℝ)
            else ∑ k ∈ Finset.univ.erase j, M i k * bpMsg f (s.1 - 1) n M k i) =
            fun s : Fin (t + 2) ↦ u s n M i j - M i j * d s n M i j := by
          funext s
          by_cases hs0 : s.1 = 0
          · simp only [u, d, hs0, ↓reduceIte, mul_zero, sub_zero]; rfl
          · simp only [u, d, hs0, ↓reduceIte]
            have hs_eq : s.1 = (s.1 - 1) + 1 := by omega
            have hbpW : bpW f s.1 n M i = ∑ k : Fin n, M i k * bpMsg f (s.1 - 1) n M k i := by
              rw [hs_eq]; rfl
            rw [hbpW, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; ring
        have hbp : bpMsg f (t + 1) n M i j =
            MvPolynomial.aeval (fun s ↦ u s n M i j - M i j * d s n M i j) (f (t + 1)) := by
          rw [bpMsg_succ, ite_eq_right hij, harg]
        rw [hbp, hS (M i j) (fun s ↦ u s n M i j) (fun s ↦ d s n M i j)]
        have hdiff : MvPolynomial.aeval (fun s ↦ u s n M i j) (f (t + 1)) +
            M i j * rem n M i j -
            MvPolynomial.aeval (fun s : Fin (t + 2) ↦ bpW f s.1 n M i) (f (t + 1)) =
            M i j * rem n M i j := by dsimp only [u]; ring
        rw [hdiff, hLeq n hn M hM i j hij, List.map_map]
        have hmul_sum : ∀ (l : List ((ℕ → ℝ) × CavityDiagram)),
            M i j * (l.map fun p ↦ p.1 n * p.2.evalCavity M i j).sum =
              (l.map fun p ↦ p.1 n * (CavityDiagram.addRootEdge p.2).evalCavity M i j).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.map_cons, List.sum_cons, mul_add, ← ihtl]
            congr 1
            rw [CavityDiagram.evalCavity_addRootEdge _ hM]; ring
        exact hmul_sum L
  obtain ⟨L, hL, hLeq⟩ := hdecomp
  obtain ⟨C, hC_nn, hC⟩ := cavityDiagram_list_even_moment_bound hA
    (fun n M i j ↦ bpMsg f t n M i j -
      MvPolynomial.aeval (fun s : Fin (t + 1) ↦ bpW f s.1 n M i) (f t))
    L 1 hL hLeq r hr
  exact ⟨C, hC_nn, fun n hn i j hij ↦ by simpa using hC n hn i j hij⟩

private theorem bpMsg_even_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i j : Fin n, i ≠ j →
      ∫ ω, bpMsg f t n (A n ω) i j ^ (2 * r) ∂P ≤ C := by
  obtain ⟨L, hL, hLeq⟩ := (bpMsg_isStrongOrderOne f t).to_orderAtMostOne
  have hL0 : ∀ u ∈ L, ∃ m : ℕ, CoeffDecayHalf u.1 m ∧ u.2.combExponentCav ≤ (m : ℤ) - (0 : ℕ) := by
    intro u hu; obtain ⟨m, hdec, hce⟩ := hL u hu; exact ⟨m, hdec, by simpa using hce⟩
  obtain ⟨C, hC_nn, hC⟩ := cavityDiagram_list_even_moment_bound hA (bpMsg f t) L 0 hL0 hLeq r hr
  exact ⟨C, hC_nn, fun n hn i j hij ↦ by simpa using hC n hn i j hij⟩

/-- Uniform $O(n^{-1/2})$ joint moment convergence of incoming BP messages
$\{m^t_{i \to j} : i \ne j\}$ to independent copies of `bpMsgState f t`. -/
theorem bpMsg_joint_moments_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (j : Fin n) (i : Fin q → Fin n),
      (∀ r : Fin q, i r ≠ j) →
      |∫ ω, (∏ r : Fin q, bpMsg f t n (A n ω) (i r) j) ∂P -
        gaussianExpect
          (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (bpMsgState f t))| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := (hA 1).1
  let evalW (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (idx : Fin n) : ℝ :=
    MvPolynomial.aeval (fun s : Fin (t + 1) ↦ bpW f s.1 n M idx) (f t)
  have hevalW_state : HasAsymptoticState evalW (bpMsgState f t) :=
    hasAsymptoticState_mvPolynomial (fun s ↦ bpW_hasAsymptoticState f s.1) (f t)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hasAsymptoticState_joint_moments_bound hA
    (q := q) (x := fun _ ↦ evalW) (X := fun _ ↦ bpMsgState f t) (fun _ ↦ hevalW_state)
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨C₀, hC₀_nn, fun n hn j i _ ↦ ?_⟩
    simpa using hC₀ n hn i
  have h2q_half : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
  have h2q_eq : 2 * 2 ^ (q - 1) = 2 ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  obtain ⟨Bm, hBm_nn, hBm⟩ := bpMsg_even_moment_bound hA f t (2 ^ (q - 1)) h2q_half
  obtain ⟨Bw, hBw_nn, hBw⟩ := isOrderAtMostOneVectorExpr_even_moment_bound hA
    (IsOrderAtMostOneVectorExpr.of_hasAsymptoticState hevalW_state) (2 ^ (q - 1)) h2q_half
  obtain ⟨Bd, hBd_nn, hBd⟩ := bpMsg_sub_evalW_even_moment_bound hA f t (2 ^ (q - 1)) h2q_half
  obtain ⟨Lm, _, hLm⟩ := (bpMsg_isStrongOrderOne f t).to_orderAtMostOne
  obtain ⟨Lw, _, hLw⟩ :=
    (IsStrongOrderOneCavityExpr.ofVectorExpr
      (IsOrderAtMostOneVectorExpr.of_hasAsymptoticState hevalW_state)).to_orderAtMostOne
  let Ld : List ((ℕ → ℝ) × CavityDiagram) := Lm ++ Lw.map fun p ↦ (fun n ↦ -p.1 n, p.2)
  let p_exp : ℝ := (1 : ℝ) / (2 ^ q : ℕ)
  let C_tele : ℝ := ∑ k : Fin q,
    ∏ r : Fin q, (if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp
  have hC_tele_nn : 0 ≤ C_tele := Finset.sum_nonneg fun k _ ↦
    Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (by
      split_ifs
      · exact hBw_nn
      · exact hBd_nn
      · exact hBm_nn) _
  refine ⟨C₀ + C_tele, add_nonneg hC₀_nn hC_tele_nn, fun n hn j i hij ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsym : ∀ ω u v, A n ω u v = A n ω v u := (hA n).2.2.2.2.2.1
  have hint_prod : ∀ (m : ℕ) (fs : Fin m → Ω → ℝ) (i_idx : Fin m → Fin n)
      (Ls : Fin m → List ((ℕ → ℝ) × CavityDiagram)),
      (∀ a ω, fs a ω = ((Ls a).map fun u ↦ u.1 n * u.2.evalCavity (A n ω) (i_idx a) j).sum) →
      Integrable (fun ω ↦ ∏ a : Fin m, fs a ω) P := by
    intro m fs i_idx Ls hLs
    have heq : (fun ω ↦ ∏ a : Fin m, fs a ω) =
        fun ω ↦ ∏ a : Fin m,
          ((Ls a).map fun u ↦ u.1 n * u.2.evalCavity (A n ω) (i_idx a) j).sum := by
      funext ω; exact Finset.prod_congr rfl fun a _ ↦ hLs a ω
    rw [heq]
    simpa [List.map_map, Function.comp_def] using
      wigner_integrable_prod_cavity_linearComb hn (hA n)
        (fun a ↦ (Ls a).map fun u ↦ (u.1 n, u.2)) i_idx (fun _ ↦ j)
  have hLd : ∀ (idx : Fin n), idx ≠ j → ∀ ω,
      bpMsg f t n (A n ω) idx j - evalW n (A n ω) idx =
        (Ld.map fun u ↦ u.1 n * u.2.evalCavity (A n ω) idx j).sum := by
    intro idx hne ω
    have hLw' := hLw n hn (A n ω) (hsym ω) idx j hne
    dsimp only at hLw'
    rw [hLm n hn (A n ω) (hsym ω) idx j hne, hLw']
    simp only [Ld, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have hneg : ∀ l : List ((ℕ → ℝ) × CavityDiagram),
        (l.map fun u ↦ -u.1 n * u.2.evalCavity (A n ω) idx j).sum =
          -(l.map fun u ↦ u.1 n * u.2.evalCavity (A n ω) idx j).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hneg Lw]; ring
  have htele : ∀ ω : Ω,
      ∏ r : Fin q, bpMsg f t n (A n ω) (i r) j - ∏ r : Fin q, evalW n (A n ω) (i r) =
        ∑ k : Fin q, ∏ r : Fin q,
          if r.1 < k.1 then evalW n (A n ω) (i r)
          else if r = k then bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)
          else bpMsg f t n (A n ω) (i r) j := by
    intro ω
    let u : ℕ → ℝ := fun r ↦ if hr : r < q then bpMsg f t n (A n ω) (i ⟨r, hr⟩) j else 1
    let v : ℕ → ℝ := fun r ↦ if hr : r < q then evalW n (A n ω) (i ⟨r, hr⟩) else 1
    have haux : ∀ m : ℕ, m ≤ q →
        ∏ r ∈ Finset.range m, u r - ∏ r ∈ Finset.range m, v r =
          ∑ k ∈ Finset.range m,
            (∏ r ∈ Finset.range k, v r) * (u k - v k) *
              (∏ r ∈ Finset.Ico (k + 1) m, u r) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
        have hstep : (∏ r ∈ Finset.range m, u r) * u m - (∏ r ∈ Finset.range m, v r) * v m =
            (∏ r ∈ Finset.range m, u r - ∏ r ∈ Finset.range m, v r) * u m +
            (∏ r ∈ Finset.range m, v r) * (u m - v m) := by ring
        rw [hstep, ih (by omega), Finset.sum_mul]
        simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [mul_assoc ((∏ r ∈ Finset.range k, v r) * (u k - v k)),
          ← Finset.prod_Ico_succ_top (by omega : k + 1 ≤ m)]
    have hq_id := haux q le_rfl
    have hprod_u : ∏ r ∈ Finset.range q, u r = ∏ r : Fin q, bpMsg f t n (A n ω) (i r) j := by
      rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun r _ ↦ by simp [u]
    have hprod_v : ∏ r ∈ Finset.range q, v r = ∏ r : Fin q, evalW n (A n ω) (i r) := by
      rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun r _ ↦ by simp [v]
    rw [hprod_u, hprod_v] at hq_id
    rw [hq_id, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let f_k : Fin q → ℝ := fun r ↦
      if r.1 < k.1 then evalW n (A n ω) (i r)
      else if r = k then bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)
      else bpMsg f t n (A n ω) (i r) j
    have hsplit : ∏ r : Fin q, f_k r =
        (∏ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.1 < k.1), f_k r) *
        f_k k *
        (∏ r ∈ Finset.univ.filter (fun r : Fin q ↦ k.1 < r.1), f_k r) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin q ↦ r.1 < k.1)]
      have hnot : Finset.univ.filter (fun r : Fin q ↦ ¬r.1 < k.1) =
          insert k (Finset.univ.filter (fun r : Fin q ↦ k.1 < r.1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hkm : k ∉ Finset.univ.filter (fun r : Fin q ↦ k.1 < r.1) := by simp
      rw [hnot, Finset.prod_insert hkm]; ring
    rw [hsplit]
    have h1 : ∏ r ∈ Finset.range k.1, v r =
        ∏ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.1 < k.1), f_k r := by
      refine Finset.prod_bij (fun r hr ↦ ⟨r, lt_trans (Finset.mem_range.mp hr) k.isLt⟩)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun r hr ↦ ⟨r.1, Finset.mem_range.mpr (Finset.mem_filter.mp hr).2, Fin.ext rfl⟩)
        (fun r hr ↦ by
          have hrk : r < k.1 := Finset.mem_range.mp hr
          dsimp only [v, f_k]
          rw [dite_eq_left (lt_trans hrk k.isLt), ite_eq_left hrk])
    have h2 : u k.1 - v k.1 = f_k k := by simp [u, v, f_k]
    have h3 : ∏ r ∈ Finset.Ico (k.1 + 1) q, u r =
        ∏ r ∈ Finset.univ.filter (fun r : Fin q ↦ k.1 < r.1), f_k r := by
      refine Finset.prod_bij (fun r hr ↦ ⟨r, (Finset.mem_Ico.mp hr).2⟩)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := (Finset.mem_Ico.mp hr).1; omega⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun r hr ↦ ⟨r.1, Finset.mem_Ico.mpr ⟨by
          have := (Finset.mem_filter.mp hr).2; omega,
          r.isLt⟩, Fin.ext rfl⟩)
        (fun r hr ↦ by
          obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hr
          have hne : (⟨r, h2'⟩ : Fin q) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          dsimp only [u, f_k]
          rw [dite_eq_left h2', ite_eq_right (by omega), ite_eq_right hne])
    rw [h1, h2, h3]
  have hterm_bd : ∀ k : Fin q,
      |∫ ω, (∏ r : Fin q,
        if r.1 < k.1 then evalW n (A n ω) (i r)
        else if r = k then bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)
        else bpMsg f t n (A n ω) (i r) j) ∂P| ≤
      (∏ r : Fin q, (if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k
    let fs : Fin q → Ω → ℝ := fun r ω ↦
      if r.1 < k.1 then evalW n (A n ω) (i r)
      else if r = k then bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)
      else bpMsg f t n (A n ω) (i r) j
    let Ls : Fin q → List ((ℕ → ℝ) × CavityDiagram) := fun r ↦
      if r.1 < k.1 then Lw else if r = k then Ld else Lm
    have hfs_eq : ∀ r ω,
        fs r ω = ((Ls r).map fun u ↦ u.1 n * u.2.evalCavity (A n ω) (i r) j).sum := by
      intro r ω
      dsimp only [fs, Ls]
      split_ifs
      · exact hLw n hn (A n ω) (hsym ω) (i r) j (hij r)
      · exact hLd (i r) (hij r) ω
      · exact hLm n hn (A n ω) (hsym ω) (i r) j (hij r)
    have hhold := multilinear_holder_pow_two (P := P) q fs
      (fun r m _ ↦ by
        have heq : (fun ω ↦ fs r ω ^ (2 ^ m)) = fun ω ↦ ∏ _ : Fin (2 ^ m), fs r ω := by
          funext ω; rw [Finset.prod_const, Finset.card_fin]
        rw [heq]
        exact hint_prod (2 ^ m) (fun _ ↦ fs r) (fun _ ↦ i r) (fun _ ↦ Ls r) (fun _ ω ↦ hfs_eq r ω))
      (fun l g m hg _ _ ↦ by
        choose idx hidx using hg
        have heq : (fun ω ↦ (∏ a : Fin l, g a ω) ^ (2 ^ m)) =
            fun ω ↦ ∏ p : Fin (2 ^ m) × Fin l, fs (idx p.2) ω := by
          funext ω
          rw [Fintype.prod_prod_type]; dsimp only
          rw [Finset.prod_const, Finset.card_fin]
          congr 1; exact Finset.prod_congr rfl fun a _ ↦ congrFun (hidx a) ω
        rw [heq]
        let eqv := (Fintype.equivFin (Fin (2 ^ m) × Fin l)).symm
        have heq2 : (fun ω ↦ ∏ p : Fin (2 ^ m) × Fin l, fs (idx p.2) ω) =
            fun ω ↦ ∏ a : Fin (Fintype.card (Fin (2 ^ m) × Fin l)), fs (idx (eqv a).2) ω := by
          funext ω; exact (Fintype.prod_equiv eqv _ _ fun _ ↦ rfl).symm
        rw [heq2]
        exact hint_prod _ (fun a ↦ fs (idx (eqv a).2)) (fun a ↦ i (idx (eqv a).2))
          (fun a ↦ Ls (idx (eqv a).2)) (fun a ω ↦ hfs_eq _ ω))
    have hfac : ∀ r : Fin q,
        (∫ ω, fs r ω ^ (2 ^ q) ∂P) ^ p_exp ≤
          (if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp *
          (if r = k then (n : ℝ) ^ (-(1 / 2 : ℝ)) else 1) := by
      intro r
      have hnn_int : 0 ≤ ∫ ω, fs r ω ^ (2 ^ q) ∂P :=
        integral_nonneg fun ω ↦ (Even.pow_of_ne_zero even_two (Nat.ne_of_gt hq_pos)).pow_nonneg _
      dsimp only [fs] at hnn_int ⊢
      by_cases hlt : r.1 < k.1
      · have hne : r ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp only [hlt, hne, ↓reduceIte, mul_one] at hnn_int ⊢
        exact Real.rpow_le_rpow hnn_int (by simpa [h2q_eq] using hBw n hn (i r)) (by positivity)
      · by_cases heq : r = k
        · subst heq
          simp only [hlt, ↓reduceIte] at hnn_int ⊢
          have hbd := hBd n hn (i r) j (hij r)
          rw [h2q_eq] at hbd
          calc (∫ ω, (bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)) ^ (2 ^ q) ∂P) ^ p_exp
              ≤ (Bd * (n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ))) ^ p_exp :=
                Real.rpow_le_rpow hnn_int hbd (by positivity)
            _ = Bd ^ p_exp * ((n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ))) ^ p_exp :=
                Real.mul_rpow hBd_nn (Real.rpow_nonneg hn_pos.le _)
            _ = Bd ^ p_exp * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                congr 1; rw [← Real.rpow_mul hn_pos.le]; congr 1
                dsimp only [p_exp]
                have h2pos : (0 : ℝ) < (2 ^ (q - 1) : ℕ) := by positivity
                have hcast : ((2 ^ q : ℕ) : ℝ) = 2 * ((2 ^ (q - 1) : ℕ) : ℝ) := by
                  rw [← h2q_eq]; push_cast; ring
                rw [hcast]; field_simp [h2pos.ne']
        · simp only [hlt, heq, ↓reduceIte, mul_one] at hnn_int ⊢
          exact Real.rpow_le_rpow hnn_int
            (by simpa [h2q_eq] using hBm n hn (i r) j (hij r)) (by positivity)
    calc |∫ ω, (∏ r : Fin q, fs r ω) ∂P|
        ≤ ∏ r : Fin q, (∫ ω, fs r ω ^ (2 ^ q) ∂P) ^ p_exp := hhold
      _ ≤ ∏ r : Fin q,
            ((if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp *
              (if r = k then (n : ℝ) ^ (-(1 / 2 : ℝ)) else 1)) :=
          Finset.prod_le_prod₀ (fun r _ ↦ Real.rpow_nonneg (integral_nonneg fun ω ↦
            (Even.pow_of_ne_zero even_two (Nat.ne_of_gt hq_pos)).pow_nonneg _) _) (fun r _ ↦ hfac r)
      _ = (∏ r : Fin q, (if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single k (fun r _ hr ↦ ite_eq_right hr)
            (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left rfl]
  have hint_m : Integrable (fun ω ↦ ∏ r : Fin q, bpMsg f t n (A n ω) (i r) j) P :=
    hint_prod q (fun r ω ↦ bpMsg f t n (A n ω) (i r) j) i (fun _ ↦ Lm)
      (fun r ω ↦ hLm n hn (A n ω) (hsym ω) (i r) j (hij r))
  have hint_w : Integrable (fun ω ↦ ∏ r : Fin q, evalW n (A n ω) (i r)) P :=
    hint_prod q (fun r ω ↦ evalW n (A n ω) (i r)) i (fun _ ↦ Lw)
      (fun r ω ↦ hLw n hn (A n ω) (hsym ω) (i r) j (hij r))
  have hint_tele : ∀ k : Fin q, Integrable (fun ω ↦ ∏ r : Fin q,
      if r.1 < k.1 then evalW n (A n ω) (i r)
      else if r = k then bpMsg f t n (A n ω) (i r) j - evalW n (A n ω) (i r)
      else bpMsg f t n (A n ω) (i r) j) P := fun k ↦
    hint_prod q _ i (fun r ↦ if r.1 < k.1 then Lw else if r = k then Ld else Lm)
      (fun r ω ↦ by
        split_ifs
        · exact hLw n hn (A n ω) (hsym ω) (i r) j (hij r)
        · exact hLd (i r) (hij r) ω
        · exact hLm n hn (A n ω) (hsym ω) (i r) j (hij r))
  have hdiff_bd : |∫ ω, (∏ r : Fin q, bpMsg f t n (A n ω) (i r) j) ∂P -
      ∫ ω, (∏ r : Fin q, evalW n (A n ω) (i r)) ∂P| ≤ C_tele * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_sub hint_m hint_w]
    simp_rw [htele]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hint_tele k)]
    calc |∑ k : Fin q, _| ≤ ∑ k : Fin q, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin q,
            (∏ r : Fin q, (if r.1 < k.1 then Bw else if r = k then Bd else Bm) ^ p_exp) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum fun k _ ↦ hterm_bd k
      _ = C_tele * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Finset.sum_mul]
  calc |∫ ω, (∏ r : Fin q, bpMsg f t n (A n ω) (i r) j) ∂P -
          gaussianExpect
            (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (bpMsgState f t))|
      ≤ |∫ ω, (∏ r : Fin q, bpMsg f t n (A n ω) (i r) j) ∂P -
            ∫ ω, (∏ r : Fin q, evalW n (A n ω) (i r)) ∂P| +
          |∫ ω, (∏ r : Fin q, evalW n (A n ω) (i r)) ∂P -
            gaussianExpect
              (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (bpMsgState f t))| :=
        abs_sub_le _ _ _
    _ ≤ C_tele * (n : ℝ) ^ (-(1 / 2 : ℝ)) + C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add hdiff_bd (hC₀ n hn i)
    _ = (C₀ + C_tele) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

private theorem gaussianExpect_rename_inl_pow {n : ℕ} (idx : Fin n) (X : OmegaSpace) :
    gaussianExpect (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx)) X) = E_Omega X := by
  classical
  let ψ : ((OneBranchTree × Unit) ⊕ UnlabeledTree) →
      ((OneBranchTree × Fin n) ⊕ UnlabeledTree) :=
    Sum.map (Prod.map id (fun _ : Unit ↦ idx)) id
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    cases u with
    | inl p =>
      cases v with
      | inl q' =>
        exact congrArg Sum.inl (Prod.ext (Prod.mk.inj (Sum.inl.inj huv)).1
          (Subsingleton.elim _ _))
      | inr _ => simp [ψ] at huv
    | inr a =>
      cases v with
      | inl _ => simp [ψ] at huv
      | inr b => exact congrArg Sum.inr (Sum.inr.inj huv)
  have hren : MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx)) X =
      MvPolynomial.rename ψ (embedOmega X) := by
    rw [embedOmega_eq, MvPolynomial.rename_rename]; rfl
  rw [hren, E_Omega_eq]
  induction (embedOmega X) using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, gaussianExpect_add, gaussianExpect_add, h₁, h₂]
  | monomial d' c =>
    rw [MvPolynomial.rename_monomial, gaussianExpect_monomial, gaussianExpect_monomial]
    congr 1
    have hsupp : (Finsupp.mapDomain ψ d').support = d'.support.image ψ := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hne; by_contra hnot; push Not at hnot
        apply hne
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right (hnot v (Finsupp.mem_support_iff.mp hv))]
      · rintro ⟨v, hv, rfl⟩
        have happ : Finsupp.mapDomain ψ d' (ψ v) = d' v := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
          · simp
          · intro w _ hne; rw [Finsupp.single_apply, ite_eq_right fun h ↦ hne (hψ_inj h)]
          · intro h; exact absurd (Finsupp.mem_support_iff.mpr hv) h
        rw [happ]; exact hv
    rw [hsupp, Finset.prod_image (fun _ _ _ _ h ↦ hψ_inj h)]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have happ : Finsupp.mapDomain ψ d' (ψ v) = d' v := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; rw [Finsupp.single_apply, ite_eq_right fun h ↦ hne (hψ_inj h)]
      · intro h; exact absurd hv h
    rw [happ]; cases v <;> rfl

private theorem gaussianExpect_mul_of_disjoint_vars {n : ℕ}
    {p q' : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ}
    (hdisj : Disjoint p.vars q'.vars) :
    gaussianExpect (p * q') = gaussianExpect p * gaussianExpect q' := by
  classical
  conv_lhs => rw [p.as_sum, q'.as_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, gaussianExpect_sum]
  conv_rhs =>
    rw [p.as_sum, q'.as_sum, gaussianExpect_sum, gaussianExpect_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [gaussianExpect_monomial, gaussianExpect_monomial, gaussianExpect_monomial]
  have hd_disj : Disjoint d₁.support d₂.support := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Finset.disjoint_left.mp hdisj
      ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d₁, hd₁, hv1⟩)
      ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d₂, hd₂, hv2⟩)
  have hsupp : (d₁ + d₂).support = d₁.support ∪ d₂.support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
    omega
  rw [hsupp, Finset.prod_union hd_disj]
  have hp1 : ∏ v ∈ d₁.support, ∫ z, z ^ ((d₁ + d₂) v) ∂gaussianReal 0 (gaussVarOf v) =
      ∏ v ∈ d₁.support, ∫ z, z ^ (d₁ v) ∂gaussianReal 0 (gaussVarOf v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have h0 : d₂ v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd_disj hv)
    simp [Finsupp.add_apply, h0]
  have hp2 : ∏ v ∈ d₂.support, ∫ z, z ^ ((d₁ + d₂) v) ∂gaussianReal 0 (gaussVarOf v) =
      ∏ v ∈ d₂.support, ∫ z, z ^ (d₂ v) ∂gaussianReal 0 (gaussVarOf v) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have h0 : d₁ v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd_disj hv)
    simp [Finsupp.add_apply, h0]
  rw [hp1, hp2]; ring

/-- **Theorem `thm:cavity-formal`** (`results-statement.tex`): for any choice of target vertices
$j_n \in [n]$, the incoming BP messages $\{m^t_{i \to j_n} : i \in [n] \setminus \{j_n\}\}$ are
asymptotically independent (`AsymptoticallyIndependent`). -/
theorem cavity_messages_asymptotically_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (f : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ) (t : ℕ)
    (j : ∀ n : ℕ, 0 < n → Fin n) :
    AsymptoticallyIndependent P
      (fun n ↦ { i : Fin n // ∀ h : 0 < n, i ≠ j n h })
      (fun n i ω ↦ if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) := by
  classical
  have : IsProbabilityMeasure P := (hA 1).1
  intro q
  obtain ⟨Cj, hCj_nn, hCj⟩ := bpMsg_joint_moments_bound hA f t q
  have hsingle : ∀ d : ℕ, d ≤ q →
      ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (jn idx : Fin n), idx ≠ jn →
        |∫ ω, bpMsg f t n (A n ω) idx jn ^ d ∂P - E_Omega (bpMsgState f t ^ d)| ≤
          Cd * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro d _
    obtain ⟨Cd, hCd_nn, hCd⟩ := bpMsg_joint_moments_bound hA f t d
    refine ⟨Cd, hCd_nn, fun n hn jn idx hne ↦ ?_⟩
    have hb := hCd n hn jn (fun _ ↦ idx) (fun _ ↦ hne)
    simp only [Finset.prod_const, Finset.card_fin] at hb
    rw [← map_pow, gaussianExpect_rename_inl_pow] at hb
    exact hb
  let C1 : ℝ := ∑ d : Fin (q + 1), Classical.choose (hsingle d.1 (Nat.le_of_lt_succ d.2))
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun d _ ↦
    (Classical.choose_spec (hsingle d.1 (Nat.le_of_lt_succ d.2))).1
  let ME : ℝ := 1 + ∑ d : Fin (q + 1), |E_Omega (bpMsgState f t ^ d.1)|
  have hME_ge1 : 1 ≤ ME := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let C_tot : ℝ := Cj + (q : ℝ) * (ME + C1) ^ q * C1
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine ⟨fun n ↦ if n = 0 then 0 else C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ)), ?_, ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul C_tot
    exact htend.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only; rw [ite_eq_right (by omega : n ≠ 0)]⟩)
  · intro n k hk
    by_cases hn0 : n = 0
    · subst hn0
      dsimp only; rw [ite_eq_left rfl]
      have hk0 : k = 0 := by
        ext i; exact Fin.elim0 i.1
      subst hk0; simp
    · dsimp only; rw [ite_eq_right hn0]
      have hn : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_rpow_le1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by norm_num)
      -- Convert k.prod into a Fin q product via list flattening
      let L : List { i : Fin n // ∀ h : 0 < n, i ≠ j n h } :=
        k.support.toList.flatMap fun i ↦ List.replicate (k i) i
      have hL_len : L.length = q := by
        rw [← hk, Finsupp.sum]
        dsimp only [L]
        rw [List.length_flatMap]
        have hmap : (k.support.toList.map fun i ↦ (List.replicate (k i) i).length) =
            k.support.toList.map k := by
          refine List.map_congr_left fun i _ ↦ List.length_replicate
        rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      let iSeq : Fin q → Fin n := fun r ↦ (L.get (Fin.cast hL_len.symm r)).1
      have hiSeq_ne : ∀ r : Fin q, iSeq r ≠ j n hn := fun r ↦
        (L.get (Fin.cast hL_len.symm r)).2 hn
      have hprod_eq : ∀ {M : Type} [CommMonoid M]
          (g : { i : Fin n // ∀ h : 0 < n, i ≠ j n h } → M),
          (∏ i ∈ k.support, g i ^ k i) = ∏ r : Fin q, g (L.get (Fin.cast hL_len.symm r)) := by
        intro M _ g
        have hflat : ∀ (l : List { i : Fin n // ∀ h : 0 < n, i ≠ j n h }),
            ((l.flatMap fun i ↦ List.replicate (k i) i).map g).prod =
              (l.map fun i ↦ g i ^ k i).prod := by
          intro l; induction l with
          | nil => simp
          | cons a tl ih =>
            simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
              List.prod_replicate, ih]
        have h1 : (L.map g).prod = ∏ i ∈ k.support, g i ^ k i := by
          dsimp only [L]
          rw [hflat, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [← h1, ← List.prod_ofFn]
        congr 1
        refine List.ext_get (by simp [hL_len]) fun r hr _ ↦ by simp
      have hLHS_eq : (fun ω ↦ k.prod fun i m ↦
          (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m) =
          fun ω ↦ ∏ r : Fin q, bpMsg f t n (A n ω) (iSeq r) (j n hn) := by
        funext ω
        have hpe := hprod_eq (M := ℝ)
          (fun i ↦ if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0)
        rw [Finsupp.prod, hpe]
        refine Finset.prod_congr rfl fun r _ ↦ by
          dsimp only [iSeq]; rw [dite_eq_left (by omega : 0 < n)]
      have hgauss_prod :
          gaussianExpect
            (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, iSeq r)) (bpMsgState f t)) =
          k.prod fun _ m ↦ E_Omega (bpMsgState f t ^ m) := by
        have h1 : (∏ r : Fin q, MvPolynomial.rename
            (fun σ ↦ (Sum.inl (σ, iSeq r) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
            (bpMsgState f t)) =
            ∏ i ∈ k.support, MvPolynomial.rename
              (fun σ ↦ (Sum.inl (σ, i.1) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
              (bpMsgState f t ^ k i) := by
          rw [← hprod_eq (fun i ↦ MvPolynomial.rename
            (fun σ ↦ (Sum.inl (σ, i.1) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
            (bpMsgState f t))]
          exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ _ _).symm
        rw [h1, Finsupp.prod]
        have hfact : ∀ s : Finset { i : Fin n // ∀ h : 0 < n, i ≠ j n h },
            gaussianExpect (∏ i ∈ s,
              MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i.1)) (bpMsgState f t ^ k i)) =
            ∏ i ∈ s, E_Omega (bpMsgState f t ^ k i) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty]
            have h1c : (1 : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ) =
                MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
            rw [h1c, gaussianExpect_C]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
              ← gaussianExpect_rename_inl_pow a.1 (bpMsgState f t ^ k a)]
            refine gaussianExpect_mul_of_disjoint_vars ?_
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have hv1' := MvPolynomial.vars_rename _ _ hv1
            obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv1'
            have hsub : ∀ u : Finset { i : Fin n // ∀ h : 0 < n, i ≠ j n h },
                (∏ b ∈ u, MvPolynomial.rename
                  (fun σ ↦ (Sum.inl (σ, b.1) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
                  (bpMsgState f t ^ k b)).vars ⊆
                u.biUnion fun b ↦ (MvPolynomial.rename
                  (fun σ ↦ (Sum.inl (σ, b.1) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
                  (bpMsgState f t ^ k b)).vars := by
              intro u
              induction u using Finset.induction_on with
              | empty => simp
              | insert b s' hb ihs =>
                rw [Finset.prod_insert hb, Finset.biUnion_insert]
                exact (MvPolynomial.vars_mul _ _).trans
                  (Finset.union_subset_union_right ihs)
            obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (hsub s hv2)
            have hvb' := MvPolynomial.vars_rename _ _ hvb
            obtain ⟨σ', _, heq⟩ := Finset.mem_image.mp hvb'
            have hab : b.1 = a.1 := (Prod.mk.inj (Sum.inl.inj heq)).2
            exact ha (Subtype.ext hab ▸ hb)
        exact hfact k.support
      have hjoint := hCj n hn (j n hn) iSeq hiSeq_ne
      rw [← hLHS_eq, hgauss_prod] at hjoint
      -- Bound product of single-coordinate differences via telescoping
      have hcard_supp : k.support.card ≤ q := by
        have h1 : k.support.card ≤ ∑ i ∈ k.support, k i := by
          calc k.support.card = ∑ _i ∈ k.support, 1 := by simp
            _ ≤ ∑ i ∈ k.support, k i := Finset.sum_le_sum fun i hi ↦
                Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        exact h1.trans_eq hk
      have hki_le : ∀ i ∈ k.support, k i ≤ q := fun i hi ↦ by
        rw [← hk, Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hfac_diff : ∀ i ∈ k.support,
          |∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ k i ∂P -
            E_Omega (bpMsgState f t ^ k i)| ≤ C1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro i hi
        have hle := hki_le i hi
        let d : Fin (q + 1) := ⟨k i, Nat.lt_succ_of_le hle⟩
        have hbd := (Classical.choose_spec (hsingle d.1 (Nat.le_of_lt_succ d.2))).2 n hn
          (j n hn) i.1 (i.2 hn)
        have hC_le : Classical.choose (hsingle d.1 (Nat.le_of_lt_succ d.2)) ≤ C1 :=
          Finset.single_le_sum (fun r _ ↦ (Classical.choose_spec
            (hsingle r.1 (Nat.le_of_lt_succ r.2))).1) (Finset.mem_univ d)
        have heq_i : (fun ω ↦ (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ k i) =
            fun ω ↦ bpMsg f t n (A n ω) i.1 (j n hn) ^ d.1 := by
          funext ω; dsimp only [d]; rw [dite_eq_left (by omega : 0 < n)]
        rw [heq_i]
        exact hbd.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _))
      have hfac_bd : ∀ i ∈ k.support,
          |E_Omega (bpMsgState f t ^ k i)| ≤ ME + C1 ∧
          |∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ k i ∂P| ≤
            ME + C1 := by
        intro i hi
        have hle := hki_le i hi
        let d : Fin (q + 1) := ⟨k i, Nat.lt_succ_of_le hle⟩
        have hE_le : |E_Omega (bpMsgState f t ^ k i)| ≤ ME := by
          have hs : |E_Omega (bpMsgState f t ^ d.1)| ≤
              ∑ r : Fin (q + 1), |E_Omega (bpMsgState f t ^ r.1)| :=
            Finset.single_le_sum (f := fun r : Fin (q + 1) ↦ |E_Omega (bpMsgState f t ^ r.1)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)
          dsimp only [ME, d] at hs ⊢; linarith
        refine ⟨by linarith, ?_⟩
        have hdiff := hfac_diff i hi
        have h1 : C1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C1 :=
          (mul_le_mul_of_nonneg_left hn_rpow_le1 hC1_nn).trans_eq (mul_one _)
        have hab := abs_sub_abs_le_abs_sub
          (∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ k i ∂P)
          (E_Omega (bpMsgState f t ^ k i))
        linarith
      -- Generic product-difference lemma
      have hprod_diff : ∀ (s : Finset { i : Fin n // ∀ h : 0 < n, i ≠ j n h })
          (u v : { i : Fin n // ∀ h : 0 < n, i ≠ j n h } → ℝ) (B δ : ℝ),
          1 ≤ B → 0 ≤ δ → (∀ i ∈ s, |u i| ≤ B ∧ |v i| ≤ B ∧ |u i - v i| ≤ δ) →
          |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ (s.card : ℝ) * B ^ s.card * δ := by
        intro s u v B δ hB1 hδ
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro h
          have ha_h := h a (Finset.mem_insert_self a s)
          have hs_h : ∀ i ∈ s, |u i| ≤ B ∧ |v i| ≤ B ∧ |u i - v i| ≤ δ :=
            fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hstep : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
              (u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
          have hpu : |∏ i ∈ s, u i| ≤ B ^ s.card := by
            rw [Finset.abs_prod]
            calc ∏ i ∈ s, |u i| ≤ ∏ _i ∈ s, B :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ (hs_h i hi).1)
              _ = B ^ s.card := by simp
          have hB_pow_le : B ^ s.card ≤ B ^ (s.card + 1) :=
            pow_le_pow_right₀ hB1 (Nat.le_succ _)
          have hB_pos : 0 ≤ B := by linarith
          calc |u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i|
              ≤ |(u a - v a) * ∏ i ∈ s, u i| + |v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| := by
                rw [hstep]; exact abs_add_le _ _
            _ = |u a - v a| * |∏ i ∈ s, u i| + |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| := by
                rw [abs_mul, abs_mul]
            _ ≤ δ * B ^ s.card + B * ((s.card : ℝ) * B ^ s.card * δ) :=
                add_le_add (mul_le_mul ha_h.2.2 hpu (abs_nonneg _) hδ)
                  (mul_le_mul ha_h.2.1 (ih hs_h) (abs_nonneg _) hB_pos)
            _ ≤ δ * B ^ (s.card + 1) + (s.card : ℝ) * B ^ (s.card + 1) * δ := by
                have h1 : δ * B ^ s.card ≤ δ * B ^ (s.card + 1) :=
                  mul_le_mul_of_nonneg_left hB_pow_le hδ
                have h2 : B * ((s.card : ℝ) * B ^ s.card * δ) =
                    (s.card : ℝ) * B ^ (s.card + 1) * δ := by rw [pow_succ]; ring
                linarith
            _ = ((s.card + 1 : ℕ) : ℝ) * B ^ (s.card + 1) * δ := by push_cast; ring
      have hpd := hprod_diff k.support
        (fun i ↦ ∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ k i ∂P)
        (fun i ↦ E_Omega (bpMsgState f t ^ k i))
        (ME + C1) (C1 * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        (by linarith) (mul_nonneg hC1_nn (Real.rpow_nonneg hn_pos.le _))
        (fun i hi ↦ ⟨(hfac_bd i hi).2, (hfac_bd i hi).1, hfac_diff i hi⟩)
      have hpd_q : |k.prod (fun i m ↦
            ∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m ∂P) -
          k.prod (fun _ m ↦ E_Omega (bpMsgState f t ^ m))| ≤
          ((q : ℝ) * (ME + C1) ^ q * C1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finsupp.prod, Finsupp.prod]
        refine hpd.trans ?_
        have hsc : (k.support.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard_supp
        have hpow : (ME + C1) ^ k.support.card ≤ (ME + C1) ^ q :=
          pow_le_pow_right₀ (by linarith) hcard_supp
        have hmul1 : (k.support.card : ℝ) * (ME + C1) ^ k.support.card ≤
            (q : ℝ) * (ME + C1) ^ q :=
          mul_le_mul hsc hpow (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1
          (mul_nonneg hC1_nn (Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ))))
        linarith
      calc |∫ ω, (k.prod fun i m ↦
              (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m) ∂P -
            k.prod (fun i m ↦
              ∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m ∂P)|
          ≤ |∫ ω, (k.prod fun i m ↦
              (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m) ∂P -
              k.prod (fun _ m ↦ E_Omega (bpMsgState f t ^ m))| +
            |k.prod (fun _ m ↦ E_Omega (bpMsgState f t ^ m)) -
              k.prod (fun i m ↦
                ∫ ω, (if h : 0 < n then bpMsg f t n (A n ω) i.1 (j n h) else 0) ^ m ∂P)| :=
            abs_sub_le _ _ _
        _ ≤ Cj * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              ((q : ℝ) * (ME + C1) ^ q * C1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [abs_sub_comm (k.prod (fun _ m ↦ E_Omega (bpMsgState f t ^ m)))]
            exact add_le_add hjoint hpd_q
        _ = C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp only [C_tot]; ring

end Papers.arxiv_2404_07881
