module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SimplyLacedSupernova
import Mathlib.Data.PNat.Defs

/-!
# Star-Shaped Equipped Fission Graph Enumeration: Lemma 8 (§4)

This module proves Lemma 8 (`counting.tex:1215–1239`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

* **Lemma 8 (`lemma8_N1_formula`)**: for every $n \ge 2$, the number $N_1(n)$ of isomorphism
  classes of equipped, star-shaped, rank-$n$ fission graphs satisfies
  $$N_1(n) = \lfloor n/2 \rfloor + \sum_{k = 2}^{n - 1} p(k) + 2 - n =
    \theta(n - 1) - \lceil n/2 \rceil.$$
-/

namespace Papers.arxiv_2410_23358

/-! ### Slope-$2$ weighted tree isomorphism builder and Lemma 8 (`counting.tex:1215–1239`) -/

private def mkPNat (x : ℕ) (hx : 0 < x) : ℕ+ := ⟨x, hx⟩

private theorem nonempty_weightedFissionTreeIso_of_slope_two
    {W₁ W₂ : WeightedFissionTree} (hs₁ : W₁.slope = 2) (hs₂ : W₂.slope = 2)
    (φ₂ : W₁.J 2 ≃ W₂.J 2)
    (φ₁ : ∀ y : W₁.J 2, {i : W₁.J 1 // W₁.π 1 i = y} ≃ {j : W₂.J 1 // W₂.π 1 j = φ₂ y})
    (hmult : ∀ (y : W₁.J 2) (x : {i : W₁.J 1 // W₁.π 1 i = y}),
      W₂.mult (φ₁ y x).1 = W₁.mult x.1) :
    Nonempty (W₁.Iso W₂) := by
  let e₁ : W₁.J 1 ≃ W₂.J 1 :=
    (Equiv.sigmaFiberEquiv (W₁.π 1)).symm.trans
      ((Equiv.sigmaCongr φ₂ φ₁).trans (Equiv.sigmaFiberEquiv (W₂.π 1)))
  have hsub : ∀ (h : ℕ+), h ≠ 1 → h ≠ 2 → Nonempty (W₁.J h ≃ W₂.J h) := by
    intro h h1 h2
    have hge3 : 3 ≤ (h : ℕ) := by
      have hv1 : (h : ℕ) ≠ 1 := fun e ↦ h1 (Subtype.ext e)
      have hv2 : (h : ℕ) ≠ 2 := fun e ↦ h2 (Subtype.ext e)
      have hpos := h.pos
      omega
    have hsucc : ((h : ℕ) - 1).succPNat = h :=
      Subtype.ext (by change ((h : ℕ) - 1) + 1 = (h : ℕ); omega)
    have hc1 : Nat.card (W₁.J h) = 1 := by
      rw [← hsucc]; exact (W₁.slope_le_iff ((h : ℕ) - 1)).mp (by omega)
    have hc2 : Nat.card (W₂.J h) = 1 := by
      rw [← hsucc]; exact (W₂.slope_le_iff ((h : ℕ) - 1)).mp (by omega)
    have hs1' : Subsingleton (W₁.J h) := (Nat.card_eq_one_iff_unique.mp hc1).1
    have hs2' : Subsingleton (W₂.J h) := (Nat.card_eq_one_iff_unique.mp hc2).1
    have hn1' : Nonempty (W₁.J h) := (Nat.card_eq_one_iff_unique.mp hc1).2
    have hn2' : Nonempty (W₂.J h) := (Nat.card_eq_one_iff_unique.mp hc2).2
    exact ⟨⟨fun _ ↦ Classical.arbitrary _, fun _ ↦ Classical.arbitrary _,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  refine ⟨
    { levelEquiv := fun h ↦
        if h1 : h = 1 then h1 ▸ e₁
        else if h2 : h = 2 then h2 ▸ φ₂
        else (hsub h h1 h2).some
      comm := fun h x ↦ by
        by_cases h1 : h = 1
        · subst h1
          have h12 : (1 : ℕ+) + 1 = 2 := by decide
          have hL : (if h1 : (1 : ℕ+) + 1 = 1 then h1.symm ▸ e₁
              else if h2 : (1 : ℕ+) + 1 = 2 then h2 ▸ φ₂ else (hsub _ h1 h2).some) =
              h12 ▸ φ₂ :=
            (dite_eq_right (c := (1 : ℕ+) + 1 = 1) (fun h ↦ absurd h (by decide))).trans
              (dite_eq_left (c := (1 : ℕ+) + 1 = 2) h12)
          have hR : (if h1 : (1 : ℕ+) = 1 then h1 ▸ e₁
              else if h2 : (1 : ℕ+) = 2 then h2 ▸ φ₂ else (hsub _ h1 h2).some) = e₁ :=
            dite_eq_left (c := (1 : ℕ+) = 1) rfl
          rw [hL, hR]
          have hcast : ∀ (k : ℕ+) (e : k = 2) (z : W₁.J k),
              (e ▸ φ₂ : W₁.J k ≃ W₂.J k) z = e.symm ▸ φ₂ (e ▸ z) := by
            intro k e z; subst e; rfl
          rw [hcast ((1 : ℕ+) + 1) h12]
          change h12.symm ▸ φ₂ (h12 ▸ W₁.π 1 x) = W₂.π 1 (φ₁ (W₁.π 1 x) ⟨x, rfl⟩).1
          rw [(φ₁ (W₁.π 1 x) ⟨x, rfl⟩).2]
        · have hs1' : h + 1 ≠ 1 := fun e ↦ by
            have hval := congrArg PNat.val e
            simp only [PNat.add_coe, PNat.val_ofNat, Nat.add_eq_right] at hval
            exact h.ne_zero hval
          have hs2' : h + 1 ≠ 2 := fun e ↦ by
            have hval := congrArg PNat.val e
            simp only [PNat.add_coe, PNat.val_ofNat, Nat.reduceEqDiff] at hval
            exact h1 (Subtype.ext hval)
          have hge3 : 3 ≤ ((h + 1 : ℕ+) : ℕ) := by
            have hv1 : ((h + 1 : ℕ+) : ℕ) ≠ 1 := fun e ↦ hs1' (Subtype.ext e)
            have hv2 : ((h + 1 : ℕ+) : ℕ) ≠ 2 := fun e ↦ hs2' (Subtype.ext e)
            have hpos := (h + 1).pos
            omega
          have hsucc : (((h + 1 : ℕ+) : ℕ) - 1).succPNat = h + 1 :=
            Subtype.ext (by change ((h + 1 : ℕ+) : ℕ) - 1 + 1 = ((h + 1 : ℕ+) : ℕ); omega)
          have hc2 : Nat.card (W₂.J (h + 1)) = 1 := by
            rw [← hsucc]; exact (W₂.slope_le_iff (((h + 1 : ℕ+) : ℕ) - 1)).mp (by omega)
          have hs2_sub : Subsingleton (W₂.J (h + 1)) := (Nat.card_eq_one_iff_unique.mp hc2).1
          exact Subsingleton.elim _ _
      mult_comm := fun x ↦ by
        simp only [↓reduceDIte]
        exact hmult (W₁.π 1 x) ⟨x, rfl⟩ }⟩

private theorem slope_canonTwoLeafWeightedTree (a b : ℕ+) :
    (canonTwoLeafWeightedTree a b).slope = 2 :=
  slope_slopeTwoTree (id : Fin 2 → Fin 2) Function.surjective_id (by simp)

private theorem rank_canonTwoLeafWeightedTree (a b : ℕ+) :
    (canonTwoLeafWeightedTree a b).rank = (a : ℕ) + (b : ℕ) := by
  have hJ1 : (canonTwoLeafWeightedTree a b).J 1 = Fin 2 := by
    simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def]
  let _ := Fintype.ofFinite ((canonTwoLeafWeightedTree a b).J 1)
  rw [(canonTwoLeafWeightedTree a b).rank_eq_sum]
  let heq : (canonTwoLeafWeightedTree a b).J 1 ≃ Fin 2 := Equiv.cast hJ1
  rw [← Fintype.sum_equiv heq.symm (fun i : Fin 2 ↦ ((if i = 0 then a else b : ℕ+) : ℕ))
    (fun x ↦ ((canonTwoLeafWeightedTree a b).mult x : ℕ))
    (fun i ↦ by
      have hsymm : heq.symm i = (i : (canonTwoLeafWeightedTree a b).J 1) := by
        dsimp only [heq]
        cases hJ1
        rfl
      rw [hsymm, canonTwoLeafWeightedTree_mult a b i])]
  exact Fin.sum_univ_two _

private theorem isStarShaped_canonTwoLeafWeightedTree (a b : ℕ+) :
    IsStarShapedTree
      (fissionGraphOfTree (canonTwoLeafWeightedTree a b).toFissionTree).supportSimpleGraph := by
  rw [isStarShapedTree_support_fissionGraphOfTree_iff (slope_canonTwoLeafWeightedTree a b)]
  refine ⟨by simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def], (0 : Fin 2), ?_⟩
  change Nat.card {i : Fin 2 // i = 0} = 1
  exact Nat.card_unique

private theorem slope_canonStarWeightedTree (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) :
    (canonStarWeightedTree d₀ L hL).slope = 2 :=
  slope_slopeTwoTree
    (fun (x : Option (Fin L.length)) ↦ match x with | none => false | some _ => true)
    (fun b ↦ match b with | false => ⟨none, rfl⟩ | true => ⟨some ⟨0, hL⟩, rfl⟩) (by simp)

private theorem rank_canonStarWeightedTree (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) :
    (canonStarWeightedTree d₀ L hL).rank = (d₀ : ℕ) + (L.map PNat.val).sum := by
  have hJ1 : (canonStarWeightedTree d₀ L hL).J 1 = Option (Fin L.length) := by
    simp [canonStarWeightedTree_J, slopeTwoJ_def]
  let _ := Fintype.ofFinite ((canonStarWeightedTree d₀ L hL).J 1)
  rw [(canonStarWeightedTree d₀ L hL).rank_eq_sum]
  let heq : (canonStarWeightedTree d₀ L hL).J 1 ≃ Option (Fin L.length) := Equiv.cast hJ1
  rw [← Fintype.sum_equiv heq.symm
    (fun x : Option (Fin L.length) ↦
      ((match x with | none => d₀ | some i => L[i] : ℕ+) : ℕ))
    (fun z ↦ ((canonStarWeightedTree d₀ L hL).mult z : ℕ))
    (fun x ↦ by
      have hsymm : heq.symm x = (x : (canonStarWeightedTree d₀ L hL).J 1) := by
        dsimp only [heq]
        cases hJ1
        rfl
      rw [hsymm, canonStarWeightedTree_mult d₀ L hL x]
      rfl)]
  rw [Fintype.sum_option]
  congr 1
  rw [← List.sum_ofFn (f := fun i : Fin L.length ↦ (L[i] : ℕ))]
  congr 1
  exact List.ext_getElem (by simp) fun i hi1 _ ↦ by simp

private theorem isStarShaped_canonStarWeightedTree (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) :
    IsStarShapedTree
      (fissionGraphOfTree (canonStarWeightedTree d₀ L hL).toFissionTree).supportSimpleGraph := by
  rw [isStarShapedTree_support_fissionGraphOfTree_iff (slope_canonStarWeightedTree d₀ L hL)]
  refine ⟨by simp [canonStarWeightedTree_J, slopeTwoJ_def], false, ?_⟩
  have hJ1 : (canonStarWeightedTree d₀ L hL).J 1 = Option (Fin L.length) := by
    simp [canonStarWeightedTree_J, slopeTwoJ_def]
  let heq : (canonStarWeightedTree d₀ L hL).J 1 ≃ Option (Fin L.length) := Equiv.cast hJ1
  have hpi : ∀ x : Option (Fin L.length),
      (canonStarWeightedTree d₀ L hL).π 1 (heq.symm x) =
        match x with | none => false | some _ => true := by
    intro x
    have hsymm : heq.symm x = (x : (canonStarWeightedTree d₀ L hL).J 1) := by
      dsimp only [heq]
      cases hJ1
      rfl
    rw [hsymm, congrFun (canonStarWeightedTree_pi d₀ L hL 1) x]
    exact eq_of_heq (heq_slopeTwoPi_one _ x)
  have huniq : Unique {i : (canonStarWeightedTree d₀ L hL).J 1 //
      (canonStarWeightedTree d₀ L hL).π 1 i = false} :=
    { default := ⟨heq.symm none, hpi none⟩
      uniq := by
        rintro ⟨i, hi⟩
        apply Subtype.ext
        apply heq.injective
        rw [Equiv.apply_symm_apply]
        have hpi' := hpi (heq i)
        rw [Equiv.symm_apply_apply, hi] at hpi'
        rcases hq : heq i with _ | j
        · rfl
        · rw [hq] at hpi'
          simp at hpi' }
  exact Nat.card_unique

private def posListOfSorted : (s : List ℕ) → (∀ x ∈ s, 0 < x) → List ℕ+
  | [], _ => []
  | x :: xs, hpos =>
    mkPNat x (hpos x (List.mem_cons_self ..)) ::
      posListOfSorted xs fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)

private theorem length_posListOfSorted :
    ∀ (s : List ℕ) (hpos : ∀ x ∈ s, 0 < x), (posListOfSorted s hpos).length = s.length
  | [], _ => rfl
  | _ :: xs, hpos => by
    simp only [posListOfSorted, List.length_cons]
    rw [length_posListOfSorted]

private theorem map_val_posListOfSorted :
    ∀ (s : List ℕ) (hpos : ∀ x ∈ s, 0 < x), (posListOfSorted s hpos).map PNat.val = s
  | [], _ => rfl
  | _ :: xs, hpos => by
    simp only [posListOfSorted, List.map_cons]
    rw [map_val_posListOfSorted]
    rfl

private theorem getElem_posListOfSorted :
    ∀ (s : List ℕ) (hpos : ∀ x ∈ s, 0 < x) (i : ℕ) (hi : i < (posListOfSorted s hpos).length),
      ((posListOfSorted s hpos)[i] : ℕ) = s[i]'(by rwa [← length_posListOfSorted s hpos])
  | [], _, _, hi => by simp [posListOfSorted] at hi
  | _ :: _, _, 0, _ => rfl
  | x :: xs, hpos, i + 1, hi =>
    getElem_posListOfSorted xs (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)) i
      (by simp only [posListOfSorted, List.length_cons] at hi; omega)

private theorem simpleGraphIso_isStarShapedTree_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsStarShapedTree G₁ ↔ IsStarShapedTree G₂ := by
  have hdeg : ∀ v : V₁, Nat.card (G₁.neighborSet v) = Nat.card (G₂.neighborSet (e v)) := fun v ↦
    Nat.card_congr
      { toFun := fun u ↦ ⟨e u.1, by change G₂.Adj (e v) (e u.1); rw [e.map_adj_iff]; exact u.2⟩
        invFun := fun w ↦ ⟨e.symm w.1, by
          change G₁.Adj v (e.symm w.1)
          rw [← e.map_adj_iff, e.apply_symm_apply]
          exact w.2⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  constructor
  · rintro ⟨ht1, c, hc⟩
    have : Nonempty V₁ := ht1.1.nonempty
    have : Nonempty V₂ := ⟨e (Classical.arbitrary V₁)⟩
    refine ⟨⟨⟨fun u v ↦ by
        have hr := (ht1.1.preconnected (e.symm u) (e.symm v)).map e.toHom
        simpa using hr⟩, fun v p hp ↦
      ht1.2 (p.map e.symm.toHom) (hp.map e.symm.injective)⟩, e c, fun w hw ↦ ?_⟩
    have hne : e.symm w ≠ c := fun h ↦ hw ((e.symm_apply_eq).mp h)
    rw [← e.apply_symm_apply w, ← hdeg]
    exact hc (e.symm w) hne
  · rintro ⟨ht2, c, hc⟩
    have : Nonempty V₂ := ht2.1.nonempty
    have : Nonempty V₁ := ⟨e.symm (Classical.arbitrary V₂)⟩
    refine ⟨⟨⟨fun u v ↦ by
        have hr := (ht2.1.preconnected (e u) (e v)).map e.symm.toHom
        simpa using hr⟩, fun v p hp ↦
      ht2.2 (p.map e.toHom) (hp.map e.injective)⟩, e.symm c, fun v hv ↦ ?_⟩
    have hne : e v ≠ c := fun h ↦ hv ((e.eq_symm_apply).mpr h)
    rw [hdeg]
    exact hc (e v) hne

private abbrev StarEquippedClass (n : ℕ) : Type :=
  {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
    ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
      IsRealizedFissionGraph E.toFissionGraph ∧
      IsStarShapedTree E.toFissionGraph.supportSimpleGraph}

private abbrev StarEquippedData (n : ℕ) : Type :=
  {P : n.Partition // P.parts.card = 2} ⊕
    Σ k : Fin (n - 2), {P : (n - (k.val + 1)).Partition // 2 ≤ P.parts.card}

private noncomputable def starDataToWeightedTree {n : ℕ} (d : StarEquippedData n) :
    WeightedFissionTree :=
  match d with
  | Sum.inl P =>
    let s := P.1.parts.sort (· ≤ ·)
    have hs_len : s.length = 2 := by rw [Multiset.length_sort, P.2]
    have ha_pos : 0 < s.headD 0 := by
      rcases hs_eq : s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hs_eq] at hs_len
      have ha_mem : a ∈ P.1.parts := by rw [← Multiset.mem_sort (· ≤ ·)]; change a ∈ s; simp [hs_eq]
      exact P.1.parts_pos ha_mem
    have hb_pos : 0 < s.tail.headD 0 := by
      rcases hs_eq : s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hs_eq] at hs_len
      have hb_mem : b ∈ P.1.parts := by rw [← Multiset.mem_sort (· ≤ ·)]; change b ∈ s; simp [hs_eq]
      exact P.1.parts_pos hb_mem
    canonTwoLeafWeightedTree (mkPNat (s.headD 0) ha_pos) (mkPNat (s.tail.headD 0) hb_pos)
  | Sum.inr ⟨k, P⟩ =>
    let s := P.1.parts.sort (· ≤ ·)
    have hs_len : 2 ≤ s.length := by rw [Multiset.length_sort]; exact P.2
    let L : List ℕ+ := posListOfSorted s fun x hx ↦
      P.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    have hL : 0 < L.length := by
      change 0 < (posListOfSorted s _).length
      rw [length_posListOfSorted]
      omega
    canonStarWeightedTree (mkPNat (k.val + 1) (Nat.succ_pos k.val)) L hL

private theorem slope_starDataToWeightedTree {n : ℕ} (d : StarEquippedData n) :
    (starDataToWeightedTree d).slope = 2 := by
  rcases d with P | ⟨k, P⟩
  · dsimp only [starDataToWeightedTree]
    exact slope_canonTwoLeafWeightedTree _ _
  · dsimp only [starDataToWeightedTree]
    exact slope_canonStarWeightedTree _ _ _

private theorem rank_starDataToWeightedTree {n : ℕ} (d : StarEquippedData n) :
    (starDataToWeightedTree d).rank = n := by
  rcases d with P | ⟨k, P⟩
  · dsimp only [starDataToWeightedTree]
    rw [rank_canonTwoLeafWeightedTree]
    set s := P.1.parts.sort (· ≤ ·)
    have hs_len : s.length = 2 := by rw [Multiset.length_sort, P.2]
    rcases hs_eq : s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hs_eq] at hs_len
    have hcoe : (([a, b] : List ℕ) : Multiset ℕ) = P.1.parts := by
      rw [← hs_eq]; exact Multiset.sort_eq P.1.parts (· ≤ ·)
    have hsum := congrArg Multiset.sum hcoe
    rw [P.1.parts_sum] at hsum
    change s.headD 0 + s.tail.headD 0 = n
    simp only [hs_eq, List.headD_cons, List.tail_cons]
    simpa using hsum
  · dsimp only [starDataToWeightedTree]
    rw [rank_canonStarWeightedTree, map_val_posListOfSorted]
    have hsum : (P.1.parts.sort (· ≤ ·)).sum = n - (k.val + 1) := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, P.1.parts_sum]
    have hk := k.isLt
    change (k.val + 1) + (P.1.parts.sort (· ≤ ·)).sum = n
    omega

private theorem isStarShaped_starDataToWeightedTree {n : ℕ} (d : StarEquippedData n) :
    IsStarShapedTree
      (fissionGraphOfTree (starDataToWeightedTree d).toFissionTree).supportSimpleGraph := by
  rcases d with P | ⟨k, P⟩
  · dsimp only [starDataToWeightedTree]
    exact isStarShaped_canonTwoLeafWeightedTree _ _
  · dsimp only [starDataToWeightedTree]
    exact isStarShaped_canonStarWeightedTree _ _ _

private theorem fissionTreeIso_leafAncestor_comm {T₁ T₂ : FissionTree} (e : T₁.Iso T₂)
    (h : ℕ+) (i : T₁.J 1) :
    e.levelEquiv h (leafAncestor T₁ h i) = leafAncestor T₂ h (e.levelEquiv 1 i) := by
  have haux : ∀ (m : ℕ) (hm : 0 < m),
      e.levelEquiv ⟨m, hm⟩ (leafAncestor T₁ ⟨m, hm⟩ i) =
        leafAncestor T₂ ⟨m, hm⟩ (e.levelEquiv 1 i) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      cases m with
      | zero => intro _; rfl
      | succ m =>
        intro hm
        let hm' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
        have h1 := T₁.ancestor_step_right (h₂ := hm') (Subtype.mk_le_mk.mpr hm'.pos) i
        have h2 := T₂.ancestor_step_right (h₂ := hm') (Subtype.mk_le_mk.mpr hm'.pos)
          (e.levelEquiv 1 i)
        have hih := ih hm'.pos
        have hcomm := e.comm hm' (leafAncestor T₁ hm' i)
        exact (congrArg (e.levelEquiv ⟨m + 2, hm⟩) h1).trans
          (hcomm.trans ((congrArg (T₂.π hm') hih).trans h2.symm))
  exact haux (h : ℕ) h.pos

private def equippedIsoOfWeightedTreeIso {W₁ W₂ : WeightedFissionTree} (e : W₁.Iso W₂) :
    (equippedFissionGraphOfWeightedTree W₁).Iso (equippedFissionGraphOfWeightedTree W₂) where
  toIso :=
    { equiv := e.levelEquiv 1
      mult_comm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          exact ((fissionGraphOfTree W₂.toFissionTree).loopless _).trans
            ((fissionGraphOfTree W₁.toFissionTree).loopless _).symm
        · have hij' : e.levelEquiv 1 i ≠ e.levelEquiv 1 j :=
            fun h ↦ hij ((e.levelEquiv 1).injective h)
          change treeEdgeMult W₂.toFissionTree (e.levelEquiv 1 i) (e.levelEquiv 1 j) =
            treeEdgeMult W₁.toFissionTree i j
          rw [treeEdgeMult_of_ne W₂.toFissionTree hij', treeEdgeMult_of_ne W₁.toFissionTree hij]
          congr 1
          have hbh : ∀ (A B : WeightedFissionTree) (f : A.Iso B) (u v : A.J 1),
              branchHeight B.toFissionTree (f.levelEquiv 1 u) (f.levelEquiv 1 v) ≤
                branchHeight A.toFissionTree u v := by
            intro A B f u v
            rcases eq_or_ne u v with rfl | huv
            · rw [branchHeight_self, branchHeight_self]
            · have hpos : 0 < branchHeight A.toFissionTree u v :=
                Nat.lt_of_lt_of_le Nat.zero_lt_two (two_le_branchHeight A.toFissionTree huv)
              let hbhPNat : ℕ+ := ⟨branchHeight A.toFissionTree u v, hpos⟩
              rw [branchHeight_le_iff B.toFissionTree _ _ (branchHeight A.toFissionTree u v) hpos,
                ← fissionTreeIso_leafAncestor_comm f.toIso hbhPNat u,
                ← fissionTreeIso_leafAncestor_comm f.toIso hbhPNat v]
              exact congrArg (f.levelEquiv hbhPNat)
                ((branchHeight_le_iff A.toFissionTree u v
                  (branchHeight A.toFissionTree u v) hpos).mp (Nat.le_refl _))
          apply le_antisymm (hbh W₁ W₂ e i j)
          have h2 := hbh W₂ W₁ e.symm (e.levelEquiv 1 i) (e.levelEquiv 1 j)
          have hi : e.symm.levelEquiv 1 (e.levelEquiv 1 i) = i :=
            (e.levelEquiv 1).symm_apply_apply i
          have hj : e.symm.levelEquiv 1 (e.levelEquiv 1 j) = j :=
            (e.levelEquiv 1).symm_apply_apply j
          rw [hi, hj] at h2
          exact h2 }
  weight_comm := e.mult_comm

private noncomputable def starRepW {n : ℕ} (c : StarEquippedClass n) : WeightedFissionTree :=
  let hc : c.1.rank = n ∧ c.1.maxMult = 2 - 1 ∧
      ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c.1 ∧
        IsRealizedFissionGraph E.toFissionGraph := by
    obtain ⟨E, hE, hreal, _⟩ := c.2.2.2
    exact ⟨c.2.1, c.2.2.1, E, hE, hreal⟩
  (Quotient.out (s := canonicalWeightedFissionTreeSetoid)
    ((weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass (k := 2) (by decide) n).symm
      ⟨c.1, hc⟩).1).toWeightedFissionTree

private theorem starRepW_of {n : ℕ} (c : StarEquippedClass n) :
    WeightedFissionTreeClass.of (starRepW c) =
      ((weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass (k := 2) (by decide) n).symm
        ⟨c.1, c.2.1, c.2.2.1,
          let ⟨E, hE, hreal, _⟩ := c.2.2.2
          ⟨E, hE, hreal⟩⟩).1 :=
  (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨(starRepW c).isoToCanonical⟩).trans
    (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) _)

private theorem starRepW_slope {n : ℕ} (c : StarEquippedClass n) : (starRepW c).slope = 2 := by
  rw [← WeightedFissionTreeClass.slope_of, starRepW_of]
  exact ((weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass
    (k := 2) (by decide) n).symm _).2.1

private theorem starRepW_rank {n : ℕ} (c : StarEquippedClass n) : (starRepW c).rank = n := by
  rw [← WeightedFissionTreeClass.rank_of, starRepW_of]
  exact ((weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass
    (k := 2) (by decide) n).symm _).2.2

private theorem starRepW_equipped_of {n : ℕ} (c : StarEquippedClass n) :
    EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree (starRepW c)) = c.1 := by
  let eW := weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass (k := 2) (by decide) n
  have hE' := eW.apply_symm_apply ⟨c.1, c.2.1, c.2.2.1,
    let ⟨E, hE, hreal, _⟩ := c.2.2.2
    ⟨E, hE, hreal⟩⟩
  exact congrArg Subtype.val hE'

private theorem starRepW_star {n : ℕ} (c : StarEquippedClass n) :
    IsStarShapedTree (fissionGraphOfTree (starRepW c).toFissionTree).supportSimpleGraph := by
  obtain ⟨E, hE, _, hstarE⟩ := c.2.2.2
  have hof : EquippedFissionGraphClass.of (equippedFissionGraphOfWeightedTree (starRepW c)) =
      EquippedFissionGraphClass.of E := (starRepW_equipped_of c).trans hE.symm
  obtain ⟨eE⟩ := EquippedFissionGraphClass.of_eq_iff.mp hof
  have hsupp : (fissionGraphOfTree (starRepW c).toFissionTree).supportSimpleGraph ≃g
      E.toFissionGraph.supportSimpleGraph :=
    { toEquiv := eE.toIso.equiv
      map_rel_iff' := fun {a b} ↦ by
        change 0 < E.toFissionGraph.mult (eE.toIso.equiv a) (eE.toIso.equiv b) ↔
          0 < (fissionGraphOfTree (starRepW c).toFissionTree).mult a b
        rw [eE.toIso.mult_comm a b]
        rfl }
  exact (simpleGraphIso_isStarShapedTree_iff hsupp).mpr hstarE

private theorem multiset_parts_ofSums {n : ℕ} {M : Multiset ℕ} (hsum : M.sum = n)
    (hpos : ∀ x ∈ M, 0 < x) :
    (Nat.Partition.ofSums n M hsum).parts = M := by
  ext z
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [Nat.Partition.count_ofSums_zero, eq_comm, Multiset.count_eq_zero]
    intro h0
    exact Nat.lt_irrefl 0 (hpos 0 h0)
  · rw [Nat.Partition.count_ofSums_of_ne_zero _ (by omega)]

private noncomputable def starEquippedToData {n : ℕ} (hn : 2 ≤ n)
    (c : StarEquippedClass n) : StarEquippedData n :=
  let _ : ∀ y : (starRepW c).J 2,
      DecidablePred (fun i : (starRepW c).J 1 ↦ (starRepW c).π 1 i = y) :=
    fun _ ↦ Classical.decPred _
  let _ : DecidablePred (fun y : (starRepW c).J 2 ↦
      y = ((isStarShapedTree_support_fissionGraphOfTree_iff
        (starRepW_slope c)).mp (starRepW_star c)).2.choose) := Classical.decPred _
  let hcond := (isStarShapedTree_support_fissionGraphOfTree_iff (starRepW_slope c)).mp
    (starRepW_star c)
  let _ := (starRepW c).finiteJ 1
  let _ := (starRepW c).finiteJ 2
  let _ := Fintype.ofFinite ((starRepW c).J 1)
  let _ := Fintype.ofFinite ((starRepW c).J 2)
  let _ : Fintype ((starRepW c).J ((1 : ℕ+) + 1)) := Fintype.ofFinite _
  let _ : DecidableEq ((starRepW c).J ((1 : ℕ+) + 1)) := Classical.decEq _
  let _ : ∀ y : (starRepW c).J 2, Fintype {i : (starRepW c).J 1 // (starRepW c).π 1 i = y} :=
    fun _ ↦ Subtype.fintype _
  let _ : DecidableEq ((starRepW c).J 2) := Classical.decEq _
  have hfc2 : Fintype.card ((starRepW c).J 2) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hcond.1
  let y₁ : (starRepW c).J 2 := hcond.2.choose
  have hy₁ : Fintype.card {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁} = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hcond.2.choose_spec
  have hc_eq : Fintype.card {y : (starRepW c).J 2 // y = y₁} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨y₁, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
  have hcomp : Fintype.card {y : (starRepW c).J 2 // y ≠ y₁} = 1 := by
    rw [Fintype.card_subtype_compl, hc_eq]; omega
  let y₂ : (starRepW c).J 2 := (Fintype.card_eq_one_iff.mp hcomp).choose.1
  have hy21 : y₂ ≠ y₁ := (Fintype.card_eq_one_iff.mp hcomp).choose.2
  have hy2_uniq : ∀ z : {y : (starRepW c).J 2 // y ≠ y₁}, z = ⟨y₂, hy21⟩ :=
    (Fintype.card_eq_one_iff.mp hcomp).choose_spec
  let F₂ := {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₂}
  let x₀ : (starRepW c).J 1 := (Fintype.card_eq_one_iff.mp hy₁).choose.1
  have hx₀ : (starRepW c).π 1 x₀ = y₁ := (Fintype.card_eq_one_iff.mp hy₁).choose.2
  have hx₀_uniq : ∀ z : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}, z = ⟨x₀, hx₀⟩ :=
    (Fintype.card_eq_one_iff.mp hy₁).choose_spec
  have hsum_split : ((starRepW c).mult x₀ : ℕ) + ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) = n := by
    have hfib : (∑ i : (starRepW c).J 1, ((starRepW c).mult i : ℕ)) =
        ∑ y : (starRepW c).J 2, ∑ i : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y},
          ((starRepW c).mult i.1 : ℕ) :=
      (Fintype.sum_fiberwise (fun i : (starRepW c).J 1 ↦ ((starRepW c).π 1 i : (starRepW c).J 2))
        (fun i ↦ ((starRepW c).mult i : ℕ))).symm
    have huniv2 : (Finset.univ : Finset ((starRepW c).J 2)) = {y₁, y₂} := by
      ext y
      simp only [Finset.mem_univ, true_iff]
      by_cases hy : y = y₁
      · exact Finset.mem_insert.mpr (Or.inl hy)
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (congrArg Subtype.val (hy2_uniq ⟨y, hy⟩))))
    have h1 : (Finset.univ : Finset {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}) =
        {⟨x₀, hx₀⟩} := by
      ext z; simp [hx₀_uniq z]
    calc ((starRepW c).mult x₀ : ℕ) + ∑ i : F₂, ((starRepW c).mult i.1 : ℕ)
        = (∑ i : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}, ((starRepW c).mult i.1 : ℕ)) +
            ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := by rw [h1, Finset.sum_singleton]
      _ = ∑ y : (starRepW c).J 2, ∑ i : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y},
            ((starRepW c).mult i.1 : ℕ) := by
          rw [huniv2, Finset.sum_pair hy21.symm]
      _ = ∑ i : (starRepW c).J 1, ((starRepW c).mult i : ℕ) := hfib.symm
      _ = (starRepW c).rank := ((starRepW c).rank_eq_sum).symm
      _ = n := starRepW_rank c
  if hcard2 : Fintype.card F₂ = 1 then
    let x₁ : (starRepW c).J 1 := (Fintype.card_eq_one_iff.mp hcard2).choose.1
    have hx₁ : (starRepW c).π 1 x₁ = y₂ := (Fintype.card_eq_one_iff.mp hcard2).choose.2
    have hsum2 : ((starRepW c).mult x₀ : ℕ) + ((starRepW c).mult x₁ : ℕ) = n := by
      have h1 : (Finset.univ : Finset F₂) = {⟨x₁, hx₁⟩} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (congrArg Subtype.val ((Fintype.card_eq_one_iff.mp hcard2).choose_spec z))
      rw [h1, Finset.sum_singleton] at hsum_split
      exact hsum_split
    have hM_sum :
        ({((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} : Multiset ℕ).sum = n := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      exact hsum2
    Sum.inl ⟨Nat.Partition.ofSums n
      {((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} hM_sum, by
      rw [multiset_parts_ofSums hM_sum (by
        intro z hz
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ((starRepW c).mult x₀).pos
        · exact ((starRepW c).mult x₁).pos)]
      simp⟩
  else
    have hpos2 : 0 < Fintype.card F₂ := by
      obtain ⟨i, hi⟩ := (starRepW c).surjective_π 1 y₂
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hge2 : 2 ≤ Fintype.card F₂ := by omega
    have hsum_ge2 : 2 ≤ ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := by
      calc 2 ≤ Fintype.card F₂ := hge2
        _ = ∑ _ : F₂, 1 := by simp
        _ ≤ ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) :=
          Finset.sum_le_sum fun i _ ↦ ((starRepW c).mult i.1).pos
    let d₀ := ((starRepW c).mult x₀ : ℕ)
    have hd₀_pos : 1 ≤ d₀ := ((starRepW c).mult x₀).pos
    have hk_lt : d₀ - 1 < n - 2 := by omega
    have hd₀_eq : d₀ - 1 + 1 = d₀ := Nat.sub_add_cancel hd₀_pos
    let M : Multiset ℕ := Finset.univ.val.map fun i : F₂ ↦ ((starRepW c).mult i.1 : ℕ)
    have hM_sum : M.sum = n - (d₀ - 1 + 1) := by
      rw [hd₀_eq]
      have h1 : M.sum = ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := rfl
      omega
    Sum.inr ⟨⟨d₀ - 1, hk_lt⟩, ⟨Nat.Partition.ofSums (n - (d₀ - 1 + 1)) M hM_sum, by
      rw [multiset_parts_ofSums hM_sum (by
        intro z hz
        simp only [M, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hz
        obtain ⟨i, rfl⟩ := hz
        exact ((starRepW c).mult i.1).pos)]
      change 2 ≤ (Finset.univ.val.map _).card
      rw [Multiset.card_map]
      exact hge2⟩⟩

private theorem list_perm_equiv_fin {α : Type*} [Fintype α] {L : List α}
    (hperm : L.Perm (Finset.univ.toList)) :
    ∃ e : α ≃ Fin L.length, ∀ a : α, L[e a] = a := by
  classical
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  let f : α → Fin L.length := fun a ↦
    ⟨L.idxOf a, List.idxOf_lt_length_of_mem
      (hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a)))⟩
  have hget : ∀ a : α, L[f a] = a := fun a ↦ List.getElem_idxOf (f a).isLt
  have hinj : Function.Injective f := fun a₁ a₂ h ↦ by
    have h1 := hget a₁
    have h2 := hget a₂
    rw [h] at h1
    exact h1.symm.trans h2
  have hcard : Fintype.card α = Fintype.card (Fin L.length) := by
    rw [Fintype.card_fin, ← Finset.card_univ, ← Finset.length_toList (Finset.univ : Finset α)]
    exact hperm.length_eq.symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), hget⟩

private noncomputable def canonTwoLeafJ1Equiv (a b : ℕ+) :
    (canonTwoLeafWeightedTree a b).J 1 ≃ Fin 2 :=
  Equiv.cast (by simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def])

private theorem canonTwoLeafWeightedTree_pi_one (a b : ℕ+)
    (i : (canonTwoLeafWeightedTree a b).J 1) :
    (canonTwoLeafWeightedTree a b).π 1 i = canonTwoLeafJ1Equiv a b i := by
  have hJ1 : (canonTwoLeafWeightedTree a b).J 1 = Fin 2 := by
    simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def]
  have hcast : canonTwoLeafJ1Equiv a b i = (i : Fin 2) := by
    dsimp only [canonTwoLeafJ1Equiv]; cases hJ1; rfl
  rw [congrFun (canonTwoLeafWeightedTree_pi a b 1) i, hcast]
  exact eq_of_heq (heq_slopeTwoPi_one (id : Fin 2 → Fin 2) i)

private theorem canonTwoLeafWeightedTree_mult_symm (a b : ℕ+) (i : Fin 2) :
    (canonTwoLeafWeightedTree a b).mult ((canonTwoLeafJ1Equiv a b).symm i) =
      if i = 0 then a else b := by
  have hJ1 : (canonTwoLeafWeightedTree a b).J 1 = Fin 2 := by
    simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def]
  have hsymm : (canonTwoLeafJ1Equiv a b).symm i = (i : (canonTwoLeafWeightedTree a b).J 1) := by
    dsimp only [canonTwoLeafJ1Equiv]; cases hJ1; rfl
  rw [hsymm, canonTwoLeafWeightedTree_mult a b i]

private theorem nonempty_iso_canonTwoLeaf_of_parts
    {W : WeightedFissionTree} (hs : W.slope = 2)
    {y₁ y₂ : W.J 2} (hy21 : y₂ ≠ y₁)
    (hy_cases : ∀ y : W.J 2, y = y₁ ∨ y = y₂)
    {x₀ x₁ : W.J 1}
    (hx₀ : W.π 1 x₀ = y₁) (hx₀_uniq : ∀ z : {i : W.J 1 // W.π 1 i = y₁}, z = ⟨x₀, hx₀⟩)
    (hx₁ : W.π 1 x₁ = y₂) (hx₁_uniq : ∀ z : {i : W.J 1 // W.π 1 i = y₂}, z = ⟨x₁, hx₁⟩)
    {n : ℕ} (P : {P : n.Partition // P.parts.card = 2})
    (hP : P.1.parts = {(W.mult x₀ : ℕ), (W.mult x₁ : ℕ)}) :
    Nonempty (W.Iso (starDataToWeightedTree (Sum.inl P))) := by
  classical
  dsimp only [starDataToWeightedTree]
  set a := (W.mult x₀ : ℕ)
  set b := (W.mult x₁ : ℕ)
  set s := P.1.parts.sort (· ≤ ·)
  have hs_sort : s = ({a, b} : Multiset ℕ).sort (· ≤ ·) := by
    dsimp only [s]; rw [hP]
  by_cases hab : a ≤ b
  · have hs_eq : s = [a, b] := by
      rw [hs_sort]
      symm
      rw [Multiset.eq_sort_iff]
      refine ⟨?_, rfl⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨hab, by simp⟩
    have h0 : s.headD 0 = a := by simp [hs_eq]
    have h1 : s.tail.headD 0 = b := by simp [hs_eq]
    let φ₂ : W.J 2 ≃ Fin 2 :=
      { toFun := fun y ↦ if y = y₁ then (0 : Fin 2) else (1 : Fin 2)
        invFun := fun i ↦ if i = 0 then y₁ else y₂
        left_inv := fun y ↦ by rcases hy_cases y with rfl | rfl <;> simp [hy21]
        right_inv := fun i ↦ by fin_cases i <;> simp [hy21] }
    refine nonempty_weightedFissionTreeIso_of_slope_two hs
      (slope_canonTwoLeafWeightedTree _ _) φ₂
      (fun y ↦ if hy : y = y₁ then
        { toFun := fun _ ↦ ⟨(canonTwoLeafJ1Equiv _ _).symm (0 : Fin 2), by
            rw [canonTwoLeafWeightedTree_pi_one, Equiv.apply_symm_apply]
            change (0 : Fin 2) = if y = y₁ then (0 : Fin 2) else (1 : Fin 2)
            split_ifs; rfl⟩
          invFun := fun _ ↦ ⟨x₀, hy.symm ▸ hx₀⟩
          left_inv := fun z ↦ by subst hy; exact (hx₀_uniq z).symm
          right_inv := fun w ↦ by
            apply Subtype.ext
            apply (canonTwoLeafJ1Equiv _ _).injective
            rw [Equiv.apply_symm_apply]
            have hw := w.2
            rw [canonTwoLeafWeightedTree_pi_one] at hw
            change _ = if y = y₁ then (0 : Fin 2) else (1 : Fin 2) at hw
            split_ifs at hw
            exact hw.symm }
      else
        have hy2 : y = y₂ := (hy_cases y).resolve_left hy
        { toFun := fun _ ↦ ⟨(canonTwoLeafJ1Equiv _ _).symm (1 : Fin 2), by
            rw [canonTwoLeafWeightedTree_pi_one, Equiv.apply_symm_apply]
            change (1 : Fin 2) = if y = y₁ then (0 : Fin 2) else (1 : Fin 2)
            split_ifs; rfl⟩
          invFun := fun _ ↦ ⟨x₁, hy2.symm ▸ hx₁⟩
          left_inv := fun z ↦ by subst hy2; exact (hx₁_uniq z).symm
          right_inv := fun w ↦ by
            apply Subtype.ext
            apply (canonTwoLeafJ1Equiv _ _).injective
            rw [Equiv.apply_symm_apply]
            have hw := w.2
            rw [canonTwoLeafWeightedTree_pi_one] at hw
            change _ = if y = y₁ then (0 : Fin 2) else (1 : Fin 2) at hw
            split_ifs at hw
            exact hw.symm })
      (fun y x ↦ by
        by_cases hy : y = y₁
        · subst hy
          have hx_eq : x = ⟨x₀, hx₀⟩ := hx₀_uniq x
          subst hx_eq
          simp only [↓reduceDIte, Equiv.coe_fn_mk]
          rw [canonTwoLeafWeightedTree_mult_symm]
          apply Subtype.ext
          change s.headD 0 = a
          exact h0
        · have hy2 : y = y₂ := (hy_cases y).resolve_left hy
          subst hy2
          have hx_eq : x = ⟨x₁, hx₁⟩ := hx₁_uniq x
          subst hx_eq
          simp only [hy21, ↓reduceDIte, Equiv.coe_fn_mk]
          rw [canonTwoLeafWeightedTree_mult_symm]
          apply Subtype.ext
          change s.tail.headD 0 = b
          exact h1)
  · have hba : b ≤ a := by omega
    have hs_eq : s = [b, a] := by
      rw [hs_sort]
      symm
      rw [Multiset.eq_sort_iff]
      refine ⟨?_, ?_⟩
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
          and_true]
        exact ⟨hba, by simp⟩
      · exact Multiset.coe_eq_coe.mpr (List.Perm.swap a b [])
    have h0 : s.headD 0 = b := by simp [hs_eq]
    have h1 : s.tail.headD 0 = a := by simp [hs_eq]
    let φ₂ : W.J 2 ≃ Fin 2 :=
      { toFun := fun y ↦ if y = y₁ then (1 : Fin 2) else (0 : Fin 2)
        invFun := fun i ↦ if i = 0 then y₂ else y₁
        left_inv := fun y ↦ by rcases hy_cases y with rfl | rfl <;> simp [hy21]
        right_inv := fun i ↦ by fin_cases i <;> simp [hy21] }
    refine nonempty_weightedFissionTreeIso_of_slope_two hs
      (slope_canonTwoLeafWeightedTree _ _) φ₂
      (fun y ↦ if hy : y = y₁ then
        { toFun := fun _ ↦ ⟨(canonTwoLeafJ1Equiv _ _).symm (1 : Fin 2), by
            rw [canonTwoLeafWeightedTree_pi_one, Equiv.apply_symm_apply]
            change (1 : Fin 2) = if y = y₁ then (1 : Fin 2) else (0 : Fin 2)
            split_ifs; rfl⟩
          invFun := fun _ ↦ ⟨x₀, hy.symm ▸ hx₀⟩
          left_inv := fun z ↦ by subst hy; exact (hx₀_uniq z).symm
          right_inv := fun w ↦ by
            apply Subtype.ext
            apply (canonTwoLeafJ1Equiv _ _).injective
            rw [Equiv.apply_symm_apply]
            have hw := w.2
            rw [canonTwoLeafWeightedTree_pi_one] at hw
            change _ = if y = y₁ then (1 : Fin 2) else (0 : Fin 2) at hw
            split_ifs at hw
            exact hw.symm }
      else
        have hy2 : y = y₂ := (hy_cases y).resolve_left hy
        { toFun := fun _ ↦ ⟨(canonTwoLeafJ1Equiv _ _).symm (0 : Fin 2), by
            rw [canonTwoLeafWeightedTree_pi_one, Equiv.apply_symm_apply]
            change (0 : Fin 2) = if y = y₁ then (1 : Fin 2) else (0 : Fin 2)
            split_ifs; rfl⟩
          invFun := fun _ ↦ ⟨x₁, hy2.symm ▸ hx₁⟩
          left_inv := fun z ↦ by subst hy2; exact (hx₁_uniq z).symm
          right_inv := fun w ↦ by
            apply Subtype.ext
            apply (canonTwoLeafJ1Equiv _ _).injective
            rw [Equiv.apply_symm_apply]
            have hw := w.2
            rw [canonTwoLeafWeightedTree_pi_one] at hw
            change _ = if y = y₁ then (1 : Fin 2) else (0 : Fin 2) at hw
            split_ifs at hw
            exact hw.symm })
      (fun y x ↦ by
        by_cases hy : y = y₁
        · subst hy
          have hx_eq : x = ⟨x₀, hx₀⟩ := hx₀_uniq x
          subst hx_eq
          simp only [↓reduceDIte, Equiv.coe_fn_mk]
          rw [canonTwoLeafWeightedTree_mult_symm]
          apply Subtype.ext
          change s.tail.headD 0 = a
          exact h1
        · have hy2 : y = y₂ := (hy_cases y).resolve_left hy
          subst hy2
          have hx_eq : x = ⟨x₁, hx₁⟩ := hx₁_uniq x
          subst hx_eq
          simp only [hy21, ↓reduceDIte, Equiv.coe_fn_mk]
          rw [canonTwoLeafWeightedTree_mult_symm]
          apply Subtype.ext
          change s.headD 0 = b
          exact h0)

private theorem exists_starData_iso {n : ℕ} (hn : 2 ≤ n) (c : StarEquippedClass n) :
    ∃ d : StarEquippedData n, Nonempty ((starRepW c).Iso (starDataToWeightedTree d)) := by
  classical
  set hcond := (isStarShapedTree_support_fissionGraphOfTree_iff (starRepW_slope c)).mp
    (starRepW_star c)
  let _ := (starRepW c).finiteJ 1
  let _ := (starRepW c).finiteJ 2
  let _ := Fintype.ofFinite ((starRepW c).J 1)
  let _ := Fintype.ofFinite ((starRepW c).J 2)
  let _ : Fintype ((starRepW c).J ((1 : ℕ+) + 1)) := Fintype.ofFinite _
  let _ : DecidableEq ((starRepW c).J ((1 : ℕ+) + 1)) := Classical.decEq _
  let _ : ∀ y : (starRepW c).J 2, Fintype {i : (starRepW c).J 1 // (starRepW c).π 1 i = y} :=
    fun _ ↦ Subtype.fintype _
  let _ : DecidableEq ((starRepW c).J 2) := Classical.decEq _
  have hfc2 : Fintype.card ((starRepW c).J 2) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hcond.1
  set y₁ : (starRepW c).J 2 := hcond.2.choose
  have hy₁ : Fintype.card {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁} = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hcond.2.choose_spec
  have hc_eq : Fintype.card {y : (starRepW c).J 2 // y = y₁} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨y₁, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
  have hcomp : Fintype.card {y : (starRepW c).J 2 // y ≠ y₁} = 1 := by
    rw [Fintype.card_subtype_compl, hc_eq]; omega
  set y₂ : (starRepW c).J 2 := (Fintype.card_eq_one_iff.mp hcomp).choose.1
  have hy21 : y₂ ≠ y₁ := (Fintype.card_eq_one_iff.mp hcomp).choose.2
  have hy2_uniq : ∀ z : {y : (starRepW c).J 2 // y ≠ y₁}, z = ⟨y₂, hy21⟩ :=
    (Fintype.card_eq_one_iff.mp hcomp).choose_spec
  set F₂ := {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₂}
  set x₀ : (starRepW c).J 1 := (Fintype.card_eq_one_iff.mp hy₁).choose.1
  have hx₀ : (starRepW c).π 1 x₀ = y₁ := (Fintype.card_eq_one_iff.mp hy₁).choose.2
  have hx₀_uniq : ∀ z : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}, z = ⟨x₀, hx₀⟩ :=
    (Fintype.card_eq_one_iff.mp hy₁).choose_spec
  have hy_cases : ∀ y : (starRepW c).J 2, y = y₁ ∨ y = y₂ := fun y ↦
    if hy : y = y₁ then Or.inl hy
    else Or.inr (congrArg Subtype.val (hy2_uniq ⟨y, hy⟩))
  have hsum_split : ((starRepW c).mult x₀ : ℕ) + ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) = n := by
    have hfib := (Fintype.sum_fiberwise
      (fun i : (starRepW c).J 1 ↦ ((starRepW c).π 1 i : (starRepW c).J 2))
      (fun i ↦ ((starRepW c).mult i : ℕ))).symm
    have huniv2 : (Finset.univ : Finset ((starRepW c).J 2)) = {y₁, y₂} := by
      ext y
      simp only [Finset.mem_univ, true_iff]
      rcases hy_cases y with rfl | rfl
      · exact Finset.mem_insert.mpr (Or.inl rfl)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have h1 : (Finset.univ : Finset {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}) =
        {⟨x₀, hx₀⟩} := by ext z; simp [hx₀_uniq z]
    calc ((starRepW c).mult x₀ : ℕ) + ∑ i : F₂, ((starRepW c).mult i.1 : ℕ)
        = (∑ i : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁}, ((starRepW c).mult i.1 : ℕ)) +
            ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := by rw [h1, Finset.sum_singleton]
      _ = ∑ y : (starRepW c).J 2, ∑ i : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y},
            ((starRepW c).mult i.1 : ℕ) := by
          rw [huniv2, Finset.sum_pair hy21.symm]
      _ = ∑ i : (starRepW c).J 1, ((starRepW c).mult i : ℕ) := hfib.symm
      _ = (starRepW c).rank := ((starRepW c).rank_eq_sum).symm
      _ = n := starRepW_rank c
  by_cases hcard2 : Fintype.card F₂ = 1
  · set x₁ : (starRepW c).J 1 := (Fintype.card_eq_one_iff.mp hcard2).choose.1
    have hx₁ : (starRepW c).π 1 x₁ = y₂ := (Fintype.card_eq_one_iff.mp hcard2).choose.2
    have hx₁_uniq : ∀ z : F₂, z = ⟨x₁, hx₁⟩ := (Fintype.card_eq_one_iff.mp hcard2).choose_spec
    have hsum2 : ((starRepW c).mult x₀ : ℕ) + ((starRepW c).mult x₁ : ℕ) = n := by
      have h1 : (Finset.univ : Finset F₂) = {⟨x₁, hx₁⟩} := by ext z; simp [hx₁_uniq z]
      rw [h1, Finset.sum_singleton] at hsum_split
      exact hsum_split
    have hM_sum :
        ({((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} : Multiset ℕ).sum = n := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      exact hsum2
    have hparts : (Nat.Partition.ofSums n
        {((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} hM_sum).parts =
        {((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} :=
      multiset_parts_ofSums hM_sum (by
        intro z hz
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ((starRepW c).mult x₀).pos
        · exact ((starRepW c).mult x₁).pos)
    refine ⟨Sum.inl ⟨Nat.Partition.ofSums n
        {((starRepW c).mult x₀ : ℕ), ((starRepW c).mult x₁ : ℕ)} hM_sum, by rw [hparts]; simp⟩, ?_⟩
    exact nonempty_iso_canonTwoLeaf_of_parts (starRepW_slope c) hy21 hy_cases
      hx₀ hx₀_uniq hx₁ hx₁_uniq _ hparts
  · have hpos2 : 0 < Fintype.card F₂ := by
      obtain ⟨i, hi⟩ := (starRepW c).surjective_π 1 y₂
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hge2 : 2 ≤ Fintype.card F₂ := by omega
    have hsum_ge2 : 2 ≤ ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := by
      calc 2 ≤ Fintype.card F₂ := hge2
        _ = ∑ _ : F₂, 1 := by simp
        _ ≤ ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) :=
          Finset.sum_le_sum fun i _ ↦ ((starRepW c).mult i.1).pos
    let d₀ := ((starRepW c).mult x₀ : ℕ)
    have hd₀_pos : 1 ≤ d₀ := ((starRepW c).mult x₀).pos
    have hk_lt : d₀ - 1 < n - 2 := by omega
    have hd₀_eq : d₀ - 1 + 1 = d₀ := Nat.sub_add_cancel hd₀_pos
    let M : Multiset ℕ := Finset.univ.val.map fun i : F₂ ↦ ((starRepW c).mult i.1 : ℕ)
    have hM_sum : M.sum = n - (d₀ - 1 + 1) := by
      rw [hd₀_eq]
      have h1 : M.sum = ∑ i : F₂, ((starRepW c).mult i.1 : ℕ) := rfl
      omega
    have hparts : (Nat.Partition.ofSums (n - (d₀ - 1 + 1)) M hM_sum).parts = M :=
      multiset_parts_ofSums hM_sum (by
        intro z hz
        simp only [M, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hz
        obtain ⟨i, rfl⟩ := hz
        exact ((starRepW c).mult i.1).pos)
    let P : {P : (n - (d₀ - 1 + 1)).Partition // 2 ≤ P.parts.card} :=
      ⟨Nat.Partition.ofSums (n - (d₀ - 1 + 1)) M hM_sum, by
        rw [hparts]; change 2 ≤ (Finset.univ.val.map _).card; rw [Multiset.card_map]; exact hge2⟩
    refine ⟨Sum.inr ⟨⟨d₀ - 1, hk_lt⟩, P⟩, ?_⟩
    dsimp only [starDataToWeightedTree]
    set s := P.1.parts.sort (· ≤ ·)
    let f : F₂ → ℕ := fun i ↦ ((starRepW c).mult i.1 : ℕ)
    have hs_perm : s.Perm (Finset.univ.toList.map f) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Multiset.sort_eq, hparts]
    have hex_perm : ∀ {l₁ l₂ : List ℕ} {xs : List F₂},
        l₁.Perm l₂ → l₂ = xs.map f → ∃ ys : List F₂, ys.Perm xs ∧ ys.map f = l₁ := by
      intro l₁ l₂ xs hp
      induction hp generalizing xs with
      | nil =>
        intro h
        cases xs with
        | nil => exact ⟨[], List.Perm.nil, rfl⟩
        | cons x xs => simp only [List.map_cons, reduceCtorEq] at h
      | cons a _ ih =>
        intro h
        rcases xs with _ | ⟨x, xs⟩
        · simp only [List.map_nil, reduceCtorEq] at h
        · simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨rfl, h'⟩
          obtain ⟨ys, hperm_ys, hmap_ys⟩ := ih h'
          exact ⟨x :: ys, hperm_ys.cons x, by simp only [List.map_cons, hmap_ys]⟩
      | swap a b _ =>
        intro h
        rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
        · simp only [List.map_nil, reduceCtorEq] at h
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at h
        · simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨y :: x :: xs, List.Perm.swap x y xs, rfl⟩
      | trans _ _ ih₁ ih₂ =>
        intro h
        obtain ⟨ys₂, hp₂, hm₂⟩ := ih₂ h
        obtain ⟨ys₁, hp₁, hm₁⟩ := ih₁ hm₂.symm
        exact ⟨ys₁, hp₁.trans hp₂, hm₁⟩
    obtain ⟨L_idx, hL_perm, hL_map⟩ := hex_perm hs_perm rfl
    obtain ⟨eF, heF⟩ := list_perm_equiv_fin hL_perm
    let L : List ℕ+ := posListOfSorted s fun x hx ↦
      P.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    have hL : 0 < L.length := by
      dsimp only [L]; rw [length_posListOfSorted, Multiset.length_sort]; have := P.2; omega
    have hkpos : 0 < d₀ - 1 + 1 := Nat.succ_pos _
    have hlen_eq : L_idx.length = L.length := by
      have h1 : L_idx.length = s.length := by
        rw [← List.length_map f, hL_map]
      rw [h1, length_posListOfSorted]
    let φ₂ : (starRepW c).J 2 ≃ Bool :=
      { toFun := fun y ↦ if y = y₁ then false else true
        invFun := fun b ↦ if b then y₂ else y₁
        left_inv := fun y ↦ by rcases hy_cases y with rfl | rfl <;> simp [hy21]
        right_inv := fun b ↦ by cases b <;> simp [hy21] }
    let W_star := canonStarWeightedTree (mkPNat (d₀ - 1 + 1) hkpos) L hL
    have hstar_pi_one : ∀ z : Option (Fin L.length),
        W_star.π 1 z = φ₂ (match z with | none => y₁ | some _ => y₂) := by
      intro z
      change slopeTwoPi
        (fun x : Option (Fin L.length) ↦ match x with | none => false | some _ => true) 1 z = _
      refine eq_of_heq ((heq_slopeTwoPi_one
        (fun x : Option (Fin L.length) ↦ match x with | none => false | some _ => true) z).trans ?_)
      cases z with
      | none =>
        dsimp only [φ₂, Equiv.coe_fn_mk]
        simp only [↓reduceIte]
        exact HEq.rfl
      | some _ =>
        dsimp only [φ₂, Equiv.coe_fn_mk]
        simp only [hy21, ↓reduceIte]
        exact HEq.rfl
    let e_y1 : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₁} ≃
        {j : W_star.J 1 // W_star.π 1 j = φ₂ y₁} :=
      { toFun := fun _ ↦ ⟨none, hstar_pi_one none⟩
        invFun := fun _ ↦ ⟨x₀, hx₀⟩
        left_inv := fun z ↦ (hx₀_uniq z).symm
        right_inv := fun w ↦ by
          apply Subtype.ext
          rcases w with ⟨none | j, hw⟩
          · rfl
          · rw [hstar_pi_one] at hw
            exact absurd (φ₂.injective hw) hy21 }
    let e_y2 : {i : (starRepW c).J 1 // (starRepW c).π 1 i = y₂} ≃
        {j : W_star.J 1 // W_star.π 1 j = φ₂ y₂} :=
      { toFun := fun x ↦
          ⟨some ⟨(eF x).val, by rw [← hlen_eq]; exact (eF x).isLt⟩, hstar_pi_one (some _)⟩
        invFun := fun w ↦
          have hw_some : ∃ j : Fin L.length, w.1 = some j := by
            rcases w with ⟨none | j, hw⟩
            · rw [hstar_pi_one] at hw
              exact absurd (φ₂.injective hw).symm hy21
            · exact ⟨j, rfl⟩
          eF.symm ⟨hw_some.choose.val, by rw [hlen_eq]; exact hw_some.choose.isLt⟩
        left_inv := fun x ↦ by
          dsimp only
          let j₀ : Fin L.length := ⟨(eF x).val, by rw [← hlen_eq]; exact (eF x).isLt⟩
          let hw_some : ∃ j : Fin L.length,
              (⟨some j₀, hstar_pi_one (some j₀)⟩ : {j // W_star.π 1 j = φ₂ y₂}).1 = some j :=
            ⟨j₀, rfl⟩
          have hch : hw_some.choose = j₀ := (Option.some.inj hw_some.choose_spec).symm
          have h1 : (⟨hw_some.choose.val, by rw [hlen_eq]; exact hw_some.choose.isLt⟩ :
              Fin L_idx.length) = eF x :=
            Fin.ext (congrArg Fin.val hch : hw_some.choose.val = (eF x).val)
          exact (congrArg eF.symm h1).trans (Equiv.symm_apply_apply eF x)
        right_inv := fun w ↦ by
          apply Subtype.ext
          rcases w with ⟨none | j, hw⟩
          · rw [hstar_pi_one] at hw
            exact absurd (φ₂.injective hw).symm hy21
          · dsimp only
            congr 1
            apply Fin.ext
            rw [Equiv.apply_symm_apply]
            dsimp only
            let hw_some : ∃ j' : Fin L.length,
                (⟨some j, hw⟩ : {j' // W_star.π 1 j' = φ₂ y₂}).1 = some j' := ⟨j, rfl⟩
            exact congrArg Fin.val (Option.some.inj hw_some.choose_spec).symm }
    let fiberEquiv : ∀ y : (starRepW c).J 2,
        {i : (starRepW c).J 1 // (starRepW c).π 1 i = y} ≃
          {j : W_star.J 1 // W_star.π 1 j = φ₂ y} := fun y ↦
      if hy : y = y₁ then by subst hy; exact e_y1
      else by have hy2 : y = y₂ := (hy_cases y).resolve_left hy; subst hy2; exact e_y2
    have hfib_y1 : fiberEquiv y₁ = e_y1 := by
      dsimp only [fiberEquiv]
      simp
    have hfib_y2 : fiberEquiv y₂ = e_y2 := by
      dsimp only [fiberEquiv]
      exact dite_eq_right (fun h ↦ absurd h hy21)
    refine nonempty_weightedFissionTreeIso_of_slope_two (starRepW_slope c)
      (slope_canonStarWeightedTree _ _ _) φ₂ fiberEquiv
      (fun y x ↦ by
        by_cases hy : y = y₁
        · subst hy
          rw [hfib_y1]
          have hx_eq : x = ⟨x₀, hx₀⟩ := hx₀_uniq x
          subst hx_eq
          apply Subtype.ext
          change (((starRepW c).mult x₀ : ℕ) - 1 + 1) = ((starRepW c).mult x₀ : ℕ)
          exact Nat.sub_add_cancel ((starRepW c).mult x₀).pos
        · have hy2 : y = y₂ := (hy_cases y).resolve_left hy
          subst hy2
          rw [hfib_y2]
          apply Subtype.ext
          change (L[(eF x).val] : ℕ) = ((starRepW c).mult x.1 : ℕ)
          rw [getElem_posListOfSorted]
          have hltL : (eF x).val < L.length := by rw [← hlen_eq]; exact (eF x).isLt
          have hltS : (eF x).val < s.length := by rwa [← length_posListOfSorted s _]
          have hltM : (eF x).val < (L_idx.map f).length := by
            rw [List.length_map]; exact (eF x).isLt
          have hmap_get : s[(eF x).val]'hltS = f (L_idx[eF x]) := by
            have h := congrArg (fun l : List ℕ ↦ l[(eF x).val]?) hL_map.symm
            rw [List.getElem?_eq_getElem hltS, List.getElem?_eq_getElem hltM,
              List.getElem_map] at h
            exact Option.some.inj h
          rw [hmap_get, heF x])

private noncomputable def leafMultiset (W : WeightedFissionTree) : Multiset ℕ :=
  let _ := W.finiteJ 1
  let _ := Fintype.ofFinite (W.J 1)
  Finset.univ.val.map fun x : W.J 1 ↦ (W.mult x : ℕ)

private theorem leafMultiset_eq_of_iso {W₁ W₂ : WeightedFissionTree} (e : W₁.Iso W₂) :
    leafMultiset W₁ = leafMultiset W₂ := by
  dsimp only [leafMultiset]
  let _ := W₁.finiteJ 1
  let _ := W₂.finiteJ 1
  let _ := Fintype.ofFinite (W₁.J 1)
  let _ := Fintype.ofFinite (W₂.J 1)
  have huniv : Finset.univ.val.map (e.levelEquiv 1) = (Finset.univ : Finset (W₂.J 1)).val :=
    congrArg Finset.val (Finset.map_univ_equiv (e.levelEquiv 1))
  rw [← huniv, Multiset.map_map]
  congr 1
  ext x
  exact (congrArg PNat.val (e.mult_comm x)).symm

private theorem leafMultiset_starDataToWeightedTree_inl {n : ℕ}
    (P : {P : n.Partition // P.parts.card = 2}) :
    leafMultiset (starDataToWeightedTree (Sum.inl P)) = P.1.parts := by
  dsimp only [leafMultiset, starDataToWeightedTree]
  set s := P.1.parts.sort (· ≤ ·)
  have hs_len : s.length = 2 := by rw [Multiset.length_sort, P.2]
  rcases hs_eq : s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hs_eq] at hs_len
  have hcoe : (([a, b] : List ℕ) : Multiset ℕ) = P.1.parts := by
    rw [← hs_eq]; exact Multiset.sort_eq P.1.parts (· ≤ ·)
  conv_rhs => rw [← hcoe]
  have ha_mem : a ∈ P.1.parts := (Multiset.mem_sort (· ≤ ·)).mp (by
    change a ∈ s; rw [hs_eq]; simp)
  have hb_mem : b ∈ P.1.parts := (Multiset.mem_sort (· ≤ ·)).mp (by
    change b ∈ s; rw [hs_eq]; simp)
  have ha_pos : 0 < s.headD 0 := by rw [hs_eq]; exact P.1.parts_pos ha_mem
  have hb_pos : 0 < s.tail.headD 0 := by rw [hs_eq]; exact P.1.parts_pos hb_mem
  let a' := mkPNat (s.headD 0) ha_pos
  let b' := mkPNat (s.tail.headD 0) hb_pos
  have hJ1 : (canonTwoLeafWeightedTree a' b').J 1 = Fin 2 := by
    simp [canonTwoLeafWeightedTree_J, slopeTwoJ_def]
  let _ := (canonTwoLeafWeightedTree a' b').finiteJ 1
  let _ := Fintype.ofFinite ((canonTwoLeafWeightedTree a' b').J 1)
  let heq : (canonTwoLeafWeightedTree a' b').J 1 ≃ Fin 2 := Equiv.cast hJ1
  have huniv : Finset.univ.val.map heq.symm =
      (Finset.univ : Finset ((canonTwoLeafWeightedTree a' b').J 1)).val :=
    congrArg Finset.val (Finset.map_univ_equiv heq.symm)
  rw [← huniv, Multiset.map_map]
  have hterm : ∀ i : Fin 2,
      ((canonTwoLeafWeightedTree a' b').mult (heq.symm i) : ℕ) = if i = 0 then a else b := by
    intro i
    have hsymm : heq.symm i = (i : (canonTwoLeafWeightedTree a' b').J 1) := by
      dsimp only [heq]; cases hJ1; rfl
    rw [hsymm, canonTwoLeafWeightedTree_mult]
    fin_cases i <;> simp [a', b', mkPNat, hs_eq]
  change (Finset.univ.val.map fun i : Fin 2 ↦
    ((canonTwoLeafWeightedTree a' b').mult (heq.symm i) : ℕ)) = _
  simp only [hterm, Fin.univ_succ, Finset.cons_val, Fin.isValue, Finset.map_val,
    Finset.univ_unique, Fin.default_eq_zero]
  rfl

private theorem leafMultiset_starDataToWeightedTree_inr {n : ℕ}
    (k : Fin (n - 2)) (P : {P : (n - (k.val + 1)).Partition // 2 ≤ P.parts.card}) :
    leafMultiset (starDataToWeightedTree (Sum.inr ⟨k, P⟩)) = (k.val + 1) ::ₘ P.1.parts := by
  dsimp only [leafMultiset, starDataToWeightedTree]
  set s := P.1.parts.sort (· ≤ ·)
  let L : List ℕ+ := posListOfSorted s fun x hx ↦
    P.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hL : 0 < L.length := by
    dsimp only [L]; rw [length_posListOfSorted, Multiset.length_sort]; have := P.2; omega
  have hkpos : 0 < k.val + 1 := Nat.succ_pos k.val
  have hJ1 : (canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).J 1 =
      Option (Fin L.length) := by
    simp [canonStarWeightedTree_J, slopeTwoJ_def]
  let _ := (canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).finiteJ 1
  let _ := Fintype.ofFinite ((canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).J 1)
  let heq : (canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).J 1 ≃
      Option (Fin L.length) := Equiv.cast hJ1
  have huniv : Finset.univ.val.map heq.symm =
      (Finset.univ : Finset ((canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).J 1)).val :=
    congrArg Finset.val (Finset.map_univ_equiv heq.symm)
  rw [← huniv, Multiset.map_map]
  have hterm : ∀ x : Option (Fin L.length),
      ((canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).mult (heq.symm x) : ℕ) =
        match x with | none => k.val + 1 | some i => (L[i] : ℕ) := by
    intro x
    have hsymm : heq.symm x =
        (x : (canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).J 1) := by
      dsimp only [heq]; cases hJ1; rfl
    rw [hsymm, canonStarWeightedTree_mult]
    rcases x with _ | i <;> rfl
  change (Finset.univ.val.map fun x : Option (Fin L.length) ↦
    ((canonStarWeightedTree (mkPNat (k.val + 1) hkpos) L hL).mult (heq.symm x) : ℕ)) = _
  simp only [hterm]
  have hopt : (Finset.univ : Finset (Option (Fin L.length))) =
      insert none (Finset.univ.image some) := by
    ext z; rcases z with _ | j <;> simp
  rw [hopt, Finset.insert_val_of_notMem (by simp), Multiset.map_cons,
    Finset.image_val_of_injOn (fun _ _ _ _ h ↦ Option.some.inj h), Multiset.map_map]
  congr 1
  have hL_coe : ((L.map PNat.val : List ℕ) : Multiset ℕ) = P.1.parts := by
    rw [map_val_posListOfSorted, ← Multiset.sort_eq P.1.parts (· ≤ ·)]
  conv_rhs => rw [← hL_coe]
  simp only [Function.comp_apply]
  have hfin : (Finset.univ.val.map fun i : Fin L.length ↦ (L[i] : ℕ)) =
      ((List.ofFn fun i : Fin L.length ↦ (L[i] : ℕ) : List ℕ) : Multiset ℕ) := by
    rw [← Fin.univ_val_map]
  rw [hfin]
  congr 1
  exact List.ext_getElem (by simp) (fun i hi₁ hi₂ ↦ by simp)

private theorem starDataToWeightedTree_iso_imp_eq {n : ℕ} {d₁ d₂ : StarEquippedData n}
    (e : (starDataToWeightedTree d₁).Iso (starDataToWeightedTree d₂)) : d₁ = d₂ := by
  have hm := leafMultiset_eq_of_iso e
  rcases d₁ with P₁ | ⟨k₁, P₁⟩ <;> rcases d₂ with P₂ | ⟨k₂, P₂⟩
  · rw [leafMultiset_starDataToWeightedTree_inl, leafMultiset_starDataToWeightedTree_inl] at hm
    exact congrArg Sum.inl (Subtype.ext (Nat.Partition.ext hm))
  · exfalso
    rw [leafMultiset_starDataToWeightedTree_inl, leafMultiset_starDataToWeightedTree_inr] at hm
    have hc := congrArg Multiset.card hm
    simp only [Multiset.card_cons] at hc
    have h1 := P₁.2
    have h2 := P₂.2
    omega
  · exfalso
    rw [leafMultiset_starDataToWeightedTree_inr, leafMultiset_starDataToWeightedTree_inl] at hm
    have hc := congrArg Multiset.card hm
    simp only [Multiset.card_cons] at hc
    have h1 := P₁.2
    have h2 := P₂.2
    omega
  · rw [leafMultiset_starDataToWeightedTree_inr, leafMultiset_starDataToWeightedTree_inr] at hm
    set W₁ := starDataToWeightedTree (Sum.inr ⟨k₁, P₁⟩)
    set W₂ := starDataToWeightedTree (Sum.inr ⟨k₂, P₂⟩)
    set s₁ := P₁.1.parts.sort (· ≤ ·)
    set s₂ := P₂.1.parts.sort (· ≤ ·)
    let L₁ : List ℕ+ := posListOfSorted s₁ fun x hx ↦
      P₁.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    let L₂ : List ℕ+ := posListOfSorted s₂ fun x hx ↦
      P₂.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    have hL₁_len : 2 ≤ L₁.length := by
      dsimp only [L₁]; rw [length_posListOfSorted, Multiset.length_sort]; exact P₁.2
    have hL₂_len : 2 ≤ L₂.length := by
      dsimp only [L₂]; rw [length_posListOfSorted, Multiset.length_sort]; exact P₂.2
    have hJ1_1 : W₁.J 1 = Option (Fin L₁.length) := by
      dsimp only [W₁, starDataToWeightedTree, L₁, s₁]
      simp [canonStarWeightedTree_J, slopeTwoJ_def]
    have hJ1_2 : W₂.J 1 = Option (Fin L₂.length) := by
      dsimp only [W₂, starDataToWeightedTree, L₂, s₂]
      simp [canonStarWeightedTree_J, slopeTwoJ_def]
    let heq₁ : W₁.J 1 ≃ Option (Fin L₁.length) := Equiv.cast hJ1_1
    let heq₂ : W₂.J 1 ≃ Option (Fin L₂.length) := Equiv.cast hJ1_2
    let x₀ : W₁.J 1 := heq₁.symm none
    have hfib₁ : Nat.card {z : W₁.J 1 // W₁.π 1 z = W₁.π 1 x₀} = 1 := by
      have huniq : Unique {z : W₁.J 1 // W₁.π 1 z = W₁.π 1 x₀} :=
        { default := ⟨x₀, rfl⟩
          uniq := by
            rintro ⟨z, hz⟩
            apply Subtype.ext
            apply heq₁.injective
            rw [Equiv.apply_symm_apply]
            have hsymm_z : heq₁.symm (heq₁ z) = (heq₁ z : W₁.J 1) := by
              dsimp only [heq₁]; cases hJ1_1; rfl
            have hsymm_0 : x₀ = (none : W₁.J 1) := by
              dsimp only [x₀, heq₁]; cases hJ1_1; rfl
            rw [← Equiv.symm_apply_apply heq₁ z, hsymm_z, hsymm_0] at hz
            have h1' : (canonStarWeightedTree (mkPNat (k₁.val + 1) (Nat.succ_pos _))
                L₁ (by omega)).π 1 (heq₁ z) =
                (canonStarWeightedTree (mkPNat (k₁.val + 1) (Nat.succ_pos _))
                L₁ (by omega)).π 1 none := hz
            have hz' := congrFun
              (canonStarWeightedTree_pi (mkPNat (k₁.val + 1) (Nat.succ_pos _)) L₁ (by omega) 1)
              (heq₁ z)
            have h0' := congrFun
              (canonStarWeightedTree_pi (mkPNat (k₁.val + 1) (Nat.succ_pos _)) L₁ (by omega) 1)
              none
            rw [hz', h0'] at h1'
            have hheq := (heq_slopeTwoPi_one
              (fun x : Option (Fin L₁.length) ↦ match x with | none => false | some _ => true)
              (heq₁ z)).symm.trans ((heq_of_eq h1').trans (heq_slopeTwoPi_one _ none))
            have hbool := eq_of_heq hheq
            rcases hq_z : heq₁ z with _ | j <;> simp [hq_z] at hbool ⊢ }
      exact Nat.card_unique
    have h12 : (1 : ℕ+) + 1 = 2 := by decide
    have hfib₂ : Nat.card {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)} = 1 := by
      rw [← hfib₁]
      refine (Nat.card_congr
        { toFun := fun (z' : {z : W₁.J 1 // W₁.π 1 z = W₁.π 1 x₀}) ↦
            (⟨e.levelEquiv 1 z'.1, by
              have h1 := e.comm 1 z'.1
              have h0 := e.comm 1 x₀
              exact h1.symm.trans ((congrArg (e.levelEquiv (1 + 1)) z'.2).trans h0)⟩ :
              {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)})
          invFun := fun (w' : {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)}) ↦
            (⟨(e.levelEquiv 1).symm w'.1, by
              have hw := w'.2
              have h1 := e.comm 1 ((e.levelEquiv 1).symm w'.1)
              rw [Equiv.apply_symm_apply] at h1
              have h0 := e.comm 1 x₀
              have hcast_inj : h12 ▸ e.levelEquiv 2 (h12 ▸ W₁.π 1 ((e.levelEquiv 1).symm w'.1)) =
                  h12 ▸ e.levelEquiv 2 (h12 ▸ W₁.π 1 x₀) :=
                h1.trans (hw.trans h0.symm)
              have hcast_inj' : ∀ (k : ℕ+) (eq : k = 2) (a b : W₂.J k),
                  eq ▸ a = eq ▸ b → a = b := by intro k eq; subst eq; exact fun _ _ h ↦ h
              exact (e.levelEquiv 2).injective (hcast_inj' ((1 : ℕ+) + 1) h12 _ _ hcast_inj)⟩ :
              {z : W₁.J 1 // W₁.π 1 z = W₁.π 1 x₀})
          left_inv := fun z' ↦ Subtype.ext ((e.levelEquiv 1).symm_apply_apply z'.1)
          right_inv := fun w' ↦ Subtype.ext ((e.levelEquiv 1).apply_symm_apply w'.1) }).symm
    have hy₀_none : heq₂ (e.levelEquiv 1 x₀) = none := by
      rcases hq : heq₂ (e.levelEquiv 1 x₀) with _ | j
      · rfl
      · exfalso
        have hpi_eq : W₂.π 1 (e.levelEquiv 1 x₀) = W₂.π 1 (heq₂.symm (some j)) := by
          rw [← hq, Equiv.symm_apply_apply]
        have hsame : ∀ a b : Fin L₂.length,
            W₂.π 1 (heq₂.symm (some a)) = W₂.π 1 (heq₂.symm (some b)) := by
          intro a b
          have ha : heq₂.symm (some a) = ((some a : Option (Fin L₂.length)) : W₂.J 1) := by
            dsimp only [heq₂]; cases hJ1_2; rfl
          have hb : heq₂.symm (some b) = ((some b : Option (Fin L₂.length)) : W₂.J 1) := by
            dsimp only [heq₂]; cases hJ1_2; rfl
          have ha' := congrFun
            (canonStarWeightedTree_pi (mkPNat (k₂.val + 1) (Nat.succ_pos _)) L₂ (by omega) 1)
            (some a)
          have hb' := congrFun
            (canonStarWeightedTree_pi (mkPNat (k₂.val + 1) (Nat.succ_pos _)) L₂ (by omega) 1)
            (some b)
          change (canonStarWeightedTree (mkPNat (k₂.val + 1) (Nat.succ_pos _)) L₂ (by omega)).π 1
              (heq₂.symm (some a)) =
            (canonStarWeightedTree (mkPNat (k₂.val + 1) (Nat.succ_pos _)) L₂ (by omega)).π 1
              (heq₂.symm (some b))
          rw [ha, hb, ha', hb']
          exact eq_of_heq ((heq_slopeTwoPi_one
              (fun x : Option (Fin L₂.length) ↦ match x with | none => false | some _ => true)
              (some a)).trans
            (heq_slopeTwoPi_one
              (fun x : Option (Fin L₂.length) ↦ match x with | none => false | some _ => true)
              (some b)).symm)
        let w₀ : {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)} :=
          ⟨heq₂.symm (some ⟨0, by omega⟩), (hsame ⟨0, by omega⟩ j).trans hpi_eq.symm⟩
        let w₁ : {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)} :=
          ⟨heq₂.symm (some ⟨1, by omega⟩), (hsame ⟨1, by omega⟩ j).trans hpi_eq.symm⟩
        have hne : w₀ ≠ w₁ := by
          intro heq_w
          have h1 := congrArg (fun w : {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)} ↦
            heq₂ w.1) heq_w
          simp only [w₀, w₁, Equiv.apply_symm_apply, Option.some.injEq, Fin.mk.injEq] at h1
          omega
        have hsub : Subsingleton {w : W₂.J 1 // W₂.π 1 w = W₂.π 1 (e.levelEquiv 1 x₀)} :=
          (Nat.card_eq_one_iff_unique.mp hfib₂).1
        exact hne (Subsingleton.elim w₀ w₁)
    have hy₀_eq : e.levelEquiv 1 x₀ = heq₂.symm none :=
      heq₂.injective (hy₀_none.trans (Equiv.apply_symm_apply heq₂ none).symm)
    have hmult_eq := e.mult_comm x₀
    rw [hy₀_eq] at hmult_eq
    have hsymm₁ : x₀ = (none : W₁.J 1) := by dsimp only [x₀, heq₁]; cases hJ1_1; rfl
    have hsymm₂ : heq₂.symm none = (none : W₂.J 1) := by dsimp only [heq₂]; cases hJ1_2; rfl
    rw [hsymm₁, hsymm₂] at hmult_eq
    change (canonStarWeightedTree (mkPNat (k₂.val + 1) (Nat.succ_pos _)) L₂ (by omega)).mult none =
      (canonStarWeightedTree (mkPNat (k₁.val + 1) (Nat.succ_pos _)) L₁ (by omega)).mult none
      at hmult_eq
    rw [canonStarWeightedTree_mult, canonStarWeightedTree_mult] at hmult_eq
    have hk_val : k₁.val = k₂.val := by
      have hv := congrArg PNat.val hmult_eq
      change k₂.val + 1 = k₁.val + 1 at hv
      omega
    have hk_eq : k₁ = k₂ := Fin.ext hk_val
    subst hk_eq
    have hP_parts : P₁.1.parts = P₂.1.parts := (Multiset.cons_inj_right (k₁.val + 1)).mp hm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Nat.Partition.ext hP_parts))))

private noncomputable def starEquippedEquivData {n : ℕ} (hn : 2 ≤ n) :
    StarEquippedClass n ≃ StarEquippedData n where
  toFun c := (exists_starData_iso hn c).choose
  invFun d :=
    let W := starDataToWeightedTree d
    let E := equippedFissionGraphOfWeightedTree W
    ⟨EquippedFissionGraphClass.of E, by
      have hsW : (starDataToWeightedTree d).slope = 2 := slope_starDataToWeightedTree d
      refine ⟨?_, ?_, E, rfl,
        ⟨(starDataToWeightedTree d).toFissionTree, by rw [hsW], ⟨FissionGraph.Iso.refl _⟩⟩,
        isStarShaped_starDataToWeightedTree d⟩
      · rw [EquippedFissionGraphClass.rank_of, rank_equippedFissionGraphOfWeightedTree]
        exact rank_starDataToWeightedTree d
      · rw [EquippedFissionGraphClass.maxMult_of]
        change (fissionGraphOfTree (starDataToWeightedTree d).toFissionTree).maxMult = 1
        rw [maxMult_fissionGraphOfTree_eq (by rw [hsW]), hsW]⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨eW⟩ := (exists_starData_iso hn c).choose_spec
    have heE : Nonempty ((equippedFissionGraphOfWeightedTree (starDataToWeightedTree
        (exists_starData_iso hn c).choose)).Iso
          (equippedFissionGraphOfWeightedTree (starRepW c))) :=
      ⟨equippedIsoOfWeightedTreeIso eW.symm⟩
    exact (EquippedFissionGraphClass.of_eq_iff.mpr heE).trans (starRepW_equipped_of c)
  right_inv d := by
    dsimp only
    let W := starDataToWeightedTree d
    let E := equippedFissionGraphOfWeightedTree W
    let c₀ : StarEquippedClass n := ⟨EquippedFissionGraphClass.of E, by
      have hsW : W.slope = 2 := slope_starDataToWeightedTree d
      refine ⟨?_, ?_, E, rfl,
        ⟨W.toFissionTree, by rw [hsW], ⟨FissionGraph.Iso.refl _⟩⟩,
        isStarShaped_starDataToWeightedTree d⟩
      · rw [EquippedFissionGraphClass.rank_of, rank_equippedFissionGraphOfWeightedTree]
        exact rank_starDataToWeightedTree d
      · rw [EquippedFissionGraphClass.maxMult_of]
        change (fissionGraphOfTree W.toFissionTree).maxMult = 1
        rw [maxMult_fissionGraphOfTree_eq (by rw [hsW]), hsW]⟩
    have hW_iso : Nonempty ((starRepW c₀).Iso W) := by
      have hof : WeightedFissionTreeClass.of (starRepW c₀) = WeightedFissionTreeClass.of W := by
        rw [starRepW_of c₀]
        let eW :=
          weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass (k := 2) (by decide) n
        let C :=
          Quotient.out (s := canonicalWeightedFissionTreeSetoid) (WeightedFissionTreeClass.of W)
        have hcanon : Nonempty (C.toWeightedFissionTree.Iso W) :=
          WeightedFissionTreeClass.of_eq_iff.mp
            ((Quotient.sound (s := canonicalWeightedFissionTreeSetoid)
                ⟨C.toWeightedFissionTree.isoToCanonical⟩).trans
              (Quotient.out_eq (WeightedFissionTreeClass.of W)))
        have hE_eq : (⟨c₀.1, c₀.2.1, c₀.2.2.1,
            let ⟨E', hE', hreal', _⟩ := c₀.2.2.2; ⟨E', hE', hreal'⟩⟩ :
            {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 2 - 1 ∧
              ∃ E, EquippedFissionGraphClass.of E = c ∧ IsRealizedFissionGraph E.toFissionGraph}) =
            eW ⟨WeightedFissionTreeClass.of W, by
              rw [WeightedFissionTreeClass.slope_of]; exact slope_starDataToWeightedTree d,
              by rw [WeightedFissionTreeClass.rank_of]; exact rank_starDataToWeightedTree d⟩ := by
          apply Subtype.ext
          dsimp only [eW]
          exact EquippedFissionGraphClass.of_eq_iff.mpr
            ⟨equippedIsoOfWeightedTreeIso hcanon.some.symm⟩
        rw [hE_eq, eW.symm_apply_apply]
      exact WeightedFissionTreeClass.of_eq_iff.mp hof
    obtain ⟨eW⟩ := hW_iso
    obtain ⟨e₁⟩ := (exists_starData_iso hn c₀).choose_spec
    exact starDataToWeightedTree_iso_imp_eq (e₁.symm.trans eW)

@[expose] public section

/-- **Lemma 8 (`counting.tex:1215–1239`)**: for every $n \ge 2$, the number $N_1(n)$ of isomorphism
classes of equipped, star-shaped, rank-$n$ fission graphs satisfies
$$N_1(n) = \lfloor n/2 \rfloor + \sum_{k = 2}^{n - 1} p(k) + 2 - n =
  \theta(n - 1) - \lceil n/2 \rceil.$$ -/
theorem lemma8_N1_formula {n : ℕ} (hn : 2 ≤ n) :
    N1 n = n / 2 + (∑ k ∈ Finset.Icc 2 (n - 1), Fintype.card k.Partition) + 2 - n ∧
      N1 n = theta (n - 1) - (n + 1) / 2 := by
  have hcard : N1 n =
      n / 2 + ∑ k : Fin (n - 2), (Fintype.card (n - (k.val + 1)).Partition - 1) := by
    change Nat.card (StarEquippedClass n) = _
    rw [Nat.card_congr (starEquippedEquivData hn), Nat.card_sum, card_partition_parts_eq_two,
      Nat.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    exact card_partition_two_le_parts (by omega)
  have hcard_icc : (Finset.Icc 2 (n - 1)).card = n - 2 := by
    rw [Nat.card_Icc]
    omega
  have hsum_eq : (∑ k : Fin (n - 2), (Fintype.card (n - (k.val + 1)).Partition - 1)) =
      (∑ m ∈ Finset.Icc 2 (n - 1), Fintype.card m.Partition) - (n - 2) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · simp
    · have hbij : (∑ k : Fin (n - 2), (Fintype.card (n - (k.val + 1)).Partition - 1)) =
          ∑ m ∈ Finset.Icc 2 (n - 1), (Fintype.card m.Partition - 1) := by
        refine Finset.sum_nbij' (fun k : Fin (n - 2) ↦ n - (k.val + 1))
          (fun m ↦ ⟨min (n - 3) (n - 1 - m), by omega⟩)
          (fun k _ ↦ Finset.mem_Icc.mpr ⟨by have := k.isLt; omega, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k _ ↦ by ext; dsimp only; have := k.isLt; omega)
          (fun m hm ↦ by
            simp only [Finset.mem_Icc] at hm
            have hmin : min (n - 3) (n - 1 - m) = n - 1 - m := Nat.min_eq_right (by omega)
            change n - (min (n - 3) (n - 1 - m) + 1) = m
            rw [hmin]
            omega)
          (fun _ _ ↦ rfl)
      rw [hbij]
      have hge1 : ∀ m ∈ Finset.Icc 2 (n - 1), 1 ≤ Fintype.card m.Partition := fun m _ ↦
        Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
      have hsub := Finset.sum_tsub_distrib (Finset.Icc 2 (n - 1)) hge1
      simpa [hcard_icc] using hsub
  have hsum_ge : n - 2 ≤ ∑ m ∈ Finset.Icc 2 (n - 1), Fintype.card m.Partition := by
    calc n - 2 = ∑ _ ∈ Finset.Icc 2 (n - 1), 1 := by
          rw [Finset.sum_const, hcard_icc, smul_eq_mul, mul_one]
      _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1), Fintype.card m.Partition :=
        Finset.sum_le_sum fun m _ ↦ Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
  have h1 : N1 n = n / 2 + (∑ k ∈ Finset.Icc 2 (n - 1), Fintype.card k.Partition) + 2 - n := by
    omega
  refine ⟨h1, ?_⟩
  rw [h1, theta_eq_two_add_sum (by omega : 1 ≤ n - 1)]
  omega

end

end Papers.arxiv_2410_23358
