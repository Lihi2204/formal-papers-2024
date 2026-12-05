module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.BrickworkLayers

/-!
# Brickwork Layer Noise and Explicit `PauliMPS` Construction

Constructs the explicit `PauliMPS` representation of brickwork noisy Pauli weights with exact bond
dimension `≤ 16 ^ d` (Section 3.2 `main.tex:278`, Algorithm 1 `main.tex:293`, Appendix C.2
`main.tex:697-723`, Eqs. (38)--(41)) under standard Lean axioms for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped BigOperators Kronecker Matrix

private lemma sum_fin_list {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t _ => simp [Fin.sum_univ_succ]

private lemma sum_map_flatMap_real {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-! ### 1. Disjoint Two-Site Transfer Evaluation and Brickwork `PauliMPS` (Appendix C.2) -/

/-- Iteratively applies a list of two-site transfer gates to a dynamic `PauliMPS`. -/
def PauliMPS.applyDisjointTwoSiteList {N : ℕ} :
    List (Σ j : ℕ, PLift (j + 1 < N) × (PauliOp × PauliOp → PauliOp × PauliOp → ℂ)) →
    (Σ χ : Fin (N + 1) → ℕ, PauliMPS N χ) → (Σ χ : Fin (N + 1) → ℕ, PauliMPS N χ)
  | [], S => S
  | ⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest, S =>
      PauliMPS.applyDisjointTwoSiteList rest ⟨_, S.2.applyTwoSiteTransfer j hj G⟩

private lemma applyDisjointTwoSiteList_bondDim {N : ℕ} :
    ∀ (pairs : List (Σ j : ℕ, PLift (j + 1 < N) × (PauliOp × PauliOp → PauliOp × PauliOp → ℂ)))
      (S : Σ χ : Fin (N + 1) → ℕ, PauliMPS N χ) (k : Fin (N + 1)),
      pairs.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      (PauliMPS.applyDisjointTwoSiteList pairs S).1 k =
        if ∃ a ∈ pairs, (k : ℕ) = a.1 + 1 then S.1 k * 16 else S.1 k
  | [], S, k, _ => by simp [PauliMPS.applyDisjointTwoSiteList]
  | ⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest, ⟨χ, M⟩, k, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [PauliMPS.applyDisjointTwoSiteList, applyDisjointTwoSiteList_bondDim rest _ k hpw.2]
    dsimp only
    rw [twoSiteBondDim_apply]
    by_cases hrest : ∃ a ∈ rest, (k : ℕ) = a.1 + 1
    · have ⟨a, ha, hka⟩ := hrest
      have hne : (k : ℕ) ≠ j + 1 := fun h ↦ hpw.1 a ha (by dsimp; omega)
      have hex : ∃ a ∈ (⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest), (k : ℕ) = a.1 + 1 :=
        ⟨a, List.mem_cons_of_mem _ ha, hka⟩
      simp only [hrest, hne, hex, ↓reduceIte]
    · by_cases hk : (k : ℕ) = j + 1
      · have hex : ∃ a ∈ (⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest), (k : ℕ) = a.1 + 1 :=
          ⟨⟨j, ⟨⟨hj⟩, G⟩⟩, List.mem_cons_self, hk⟩
        simp only [hrest, hex, ↓reduceIte]
        simp only [hk, ↓reduceIte]
      · have hnex : ¬∃ a ∈ (⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest), (k : ℕ) = a.1 + 1 := by
          rintro ⟨a, ha, hka⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hk hka
          · exact hrest ⟨a, ha', hka⟩
        simp only [hrest, hk, hnex, ↓reduceIte]

private def cnotPair (p : PauliOp × PauliOp) : PauliOp × PauliOp :=
  (cnotPauliPerm ![p.1, p.2] 0, cnotPauliPerm ![p.1, p.2] 1)

private lemma applyDisjointTwoSiteList_det_eval {N : ℕ} :
    ∀ (pairs : List (Σ j : ℕ, PLift (j + 1 < N) × (PauliOp × PauliOp → PauliOp × PauliOp → ℂ)))
      (d : ℕ → PauliOp × PauliOp → ℂ),
      (∀ a ∈ pairs, ∀ r p, a.2.2 r p = if r = cnotPair p then d a.1 p else 0) →
      pairs.Pairwise (fun a b ↦ a.1 + 1 < b.1) →
      ∀ (S : Σ χ : Fin (N + 1) → ℕ, PauliMPS N χ) (P : PauliString N),
      (PauliMPS.applyDisjointTwoSiteList pairs S).2.eval P =
        (pairs.map fun a ↦ d a.1 (P ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩,
          P ⟨a.1 + 1, a.2.1.down⟩)).prod *
          S.2.eval (pairs.foldr (fun a Q ↦ updateTwo Q a.1
            (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).1
            (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).2)
            P)
  | [], _, _, _, S, P => by simp [PauliMPS.applyDisjointTwoSiteList]
  | ⟨j, ⟨⟨hj⟩, G⟩⟩ :: rest, d, hG, hpw, ⟨χ, M⟩, P => by
    rw [List.pairwise_cons] at hpw
    rw [PauliMPS.applyDisjointTwoSiteList, applyDisjointTwoSiteList_det_eval rest d
      (fun a ha ↦ hG a (List.mem_cons_of_mem _ ha)) hpw.2]
    rw [PauliMPS.applyTwoSiteTransfer_eval]
    have hdet (Q : PauliString N) :
        (∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
          G (q₀, q₁) (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩) *
            M.eval (updateTwo Q j q₀ q₁)) =
        d j (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩) *
          M.eval (updateTwo Q j
            (cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩)).1
            (cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩)).2) := by
      have hGj := hG ⟨j, ⟨⟨hj⟩, G⟩⟩ List.mem_cons_self
      dsimp only at hGj
      simp_rw [hGj]
      let cp := cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩)
      rw [Finset.sum_eq_single cp.1]
      · rw [Finset.sum_eq_single cp.2]
        · have heq : (cp.1, cp.2) = cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩) :=
            Prod.mk.eta
          simp only [heq, ↓reduceIte]; rfl
        · intro q₁ _ hq₁
          have hne : (cp.1, q₁) ≠ cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩) :=
            fun h ↦ hq₁ (congrArg Prod.snd h)
          simp only [hne, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q₀ _ hq₀
        refine Finset.sum_eq_zero fun q₁ _ ↦ ?_
        have hne : (q₀, q₁) ≠ cnotPair (Q ⟨j, Nat.lt_of_succ_lt hj⟩, Q ⟨j + 1, hj⟩) :=
          fun h ↦ hq₀ (congrArg Prod.fst h)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdet]
    have hfold_stay :
        ∀ (l : List (Σ j : ℕ, PLift (j + 1 < N) × (PauliOp × PauliOp → PauliOp × PauliOp → ℂ)))
        (hl : ∀ b ∈ l, j + 1 < b.1) (Q : PauliString N) (i : Fin N) (hi : (i : ℕ) ≤ j + 1),
        (l.foldr (fun a Q' ↦ updateTwo Q' a.1
          (cnotPair (Q' ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q' ⟨a.1 + 1, a.2.1.down⟩)).1
          (cnotPair (Q' ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q' ⟨a.1 + 1, a.2.1.down⟩)).2)
          Q) i = Q i := by
      intro l hl Q i hi; induction l with
      | nil => rfl
      | cons b t iht =>
        dsimp only [List.foldr]; rw [updateTwo_apply]
        have hbt := hl b List.mem_cons_self
        have hn1 : (i : ℕ) ≠ b.1 := by omega
        have hn2 : (i : ℕ) ≠ b.1 + 1 := by omega
        simp [hn1, hn2, iht (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
    have hj0 := hfold_stay rest hpw.1 P ⟨j, Nat.lt_of_succ_lt hj⟩ (Nat.le_succ j)
    have hj1 := hfold_stay rest hpw.1 P ⟨j + 1, hj⟩ le_rfl
    dsimp only
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, hj0, hj1]
    ring

private def evenEdges : ∀ (N : ℕ), List { j : ℕ // j + 1 < N }
  | 0 => []
  | 1 => []
  | N + 2 => ⟨0, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩ ::
      (evenEdges N).map fun e ↦ ⟨e.1 + 2, by omega⟩

private def oddEdges : ∀ (N : ℕ), List { j : ℕ // j + 1 < N }
  | 0 => []
  | N + 1 => (evenEdges N).map fun e ↦ ⟨e.1 + 1, by omega⟩

private lemma evenEdges_even : ∀ (N : ℕ) (e : { j : ℕ // j + 1 < N }),
    e ∈ evenEdges N → e.1 % 2 = 0
  | 0, _, he => by simp [evenEdges] at he
  | 1, _, he => by simp [evenEdges] at he
  | N + 2, e, he => by
    simp only [evenEdges, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · simp
    · have ih := evenEdges_even N e' he'; dsimp only; omega

private lemma oddEdges_odd (N : ℕ) (e : { j : ℕ // j + 1 < N }) (he : e ∈ oddEdges N) :
    e.1 % 2 = 1 := by
  cases N with
  | zero => simp [oddEdges] at he
  | succ N =>
    simp only [oddEdges, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
    have := evenEdges_even N e' he'; dsimp only; omega

private lemma evenEdges_pairwise : ∀ (N : ℕ), (evenEdges N).Pairwise (fun a b ↦ a.1 + 1 < b.1)
  | 0 => List.Pairwise.nil
  | 1 => List.Pairwise.nil
  | N + 2 => by
    rw [evenEdges, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_,
      List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (evenEdges_pairwise N)⟩
    simp only [List.mem_map] at hb; rcases hb with ⟨e, _, rfl⟩; dsimp only; omega

private lemma oddEdges_pairwise (N : ℕ) : (oddEdges N).Pairwise (fun a b ↦ a.1 + 1 < b.1) := by
  cases N with
  | zero => exact List.Pairwise.nil
  | succ N => exact List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (evenEdges_pairwise N)

private def edgePauliTerm {N : ℕ} (j : ℕ) (a b : PauliOp) : PauliString N :=
  fun k ↦ if (k : ℕ) = j then a else if (k : ℕ) = j + 1 then b else .I

/-- Single-layer sparse Pauli-Lindblad noise list combining single-site terms and edge-local
two-qubit terms on `edges`. -/
noncomputable def brickworkLayerNoise (N : ℕ) (siteNoise : Fin N → List (ℝ × PauliOp))
    (edges : List { j : ℕ // j + 1 < N }) (edgeNoise : ℕ → List (ℝ × PauliOp × PauliOp)) :
    List (ℝ × PauliString N) :=
  ((List.finRange N).flatMap fun j ↦ (siteNoise j).map fun t ↦ (t.1, singleSitePauli j t.2)) ++
    (edges.flatMap fun e ↦ (edgeNoise e.1).map fun t ↦ (t.1, edgePauliTerm e.1 t.2.1 t.2.2))

private lemma pauliLindbladDamping_brickworkLayerNoise (N : ℕ)
    (siteNoise : Fin N → List (ℝ × PauliOp)) (edges : List { j : ℕ // j + 1 < N })
    (edgeNoise : ℕ → List (ℝ × PauliOp × PauliOp)) (P : PauliString N) :
    pauliLindbladDamping (brickworkLayerNoise N siteNoise edges edgeNoise) P =
      (∏ j : Fin N, pauliLindbladDamping ((siteNoise j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2))
        (fun _ ↦ P j)) *
      (edges.map fun e ↦ pauliLindbladDamping
        ((edgeNoise e.1).map fun t ↦ (t.1, ![t.2.1, t.2.2]))
        ![P ⟨e.1, Nat.lt_of_succ_lt e.2⟩, P ⟨e.1 + 1, e.2⟩]).prod := by
  rw [brickworkLayerNoise, pauliLindbladDamping_append]; congr 1
  · rw [pauliLindbladDamping_def, sum_fin_list _
      (fun (t : ℝ × PauliString N) ↦
        if ¬Commute (pauliStringOp t.2) (pauliStringOp P) then t.1 else 0),
      sum_map_flatMap_real, ← List.ofFn_eq_map, Fin.sum_ofFn]
    simp_rw [pauliLindbladDamping_def]
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [sum_fin_list _ (fun (t : ℝ × PauliString 1) ↦ if ¬Commute (pauliStringOp t.2)
      (pauliStringOp (fun _ : Fin 1 ↦ P j)) then t.1 else 0), List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun t _ ↦ ?_; dsimp only [Function.comp_def]
    have hcomm : Commute (pauliStringOp (singleSitePauli j t.2)) (pauliStringOp P) ↔
        Commute (pauliStringOp (fun _ : Fin 1 ↦ t.2)) (pauliStringOp (fun _ : Fin 1 ↦ P j)) := by
      rw [pauliStringOp_commute_iff_even, pauliStringOp_commute_iff_even]
      have hl : (Finset.univ.filter fun k : Fin N ↦
          singleSitePauli j t.2 k ≠ .I ∧ P k ≠ .I ∧ singleSitePauli j t.2 k ≠ P k) =
          if t.2 ≠ .I ∧ P j ≠ .I ∧ t.2 ≠ P j then {j} else ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleSitePauli_apply]
        by_cases hk : k = j
        · subst hk; split_ifs with h <;> simp_all
        · simp only [hk, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff]
          split_ifs <;> simp [hk]
      have hr : (Finset.univ.filter fun _ : Fin 1 ↦ t.2 ≠ .I ∧ P j ≠ .I ∧ t.2 ≠ P j) =
          if t.2 ≠ .I ∧ P j ≠ .I ∧ t.2 ≠ P j then {0} else ∅ := by
        ext k; simp [Fin.eq_zero k]
      rw [hl, hr]; split_ifs <;> simp
    simp [hcomm]
  · rw [pauliLindbladDamping_def, sum_fin_list _
      (fun (t : ℝ × PauliString N) ↦
        if ¬Commute (pauliStringOp t.2) (pauliStringOp P) then t.1 else 0),
      sum_map_flatMap_real]
    have hprod : ∀ l : List { j : ℕ // j + 1 < N }, ∀ f : { j : ℕ // j + 1 < N } → ℝ,
        Real.exp (-2 * (l.map f).sum) = (l.map fun e ↦ Real.exp (-2 * f e)).prod := by
      intro l f; induction l with
      | nil => simp
      | cons a t ih => rw [List.map_cons, List.sum_cons, mul_add, Real.exp_add, ih]; rfl
    rw [hprod]; congr 1; refine List.map_congr_left fun e _ ↦ ?_
    rw [pauliLindbladDamping_def]; congr 2
    rw [sum_fin_list _ (fun (t : ℝ × PauliString 2) ↦ if ¬Commute (pauliStringOp t.2)
      (pauliStringOp ![P ⟨e.1, Nat.lt_of_succ_lt e.2⟩, P ⟨e.1 + 1, e.2⟩]) then t.1 else 0),
      List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun t _ ↦ ?_; dsimp only [Function.comp_def]
    have hcomm : Commute (pauliStringOp (edgePauliTerm e.1 t.2.1 t.2.2)) (pauliStringOp P) ↔
        Commute (pauliStringOp ![t.2.1, t.2.2])
          (pauliStringOp ![P ⟨e.1, Nat.lt_of_succ_lt e.2⟩, P ⟨e.1 + 1, e.2⟩]) := by
      rw [pauliStringOp_commute_iff_even, pauliStringOp_commute_iff_even]
      let fL : Fin N → Prop := fun k ↦ edgePauliTerm e.1 t.2.1 t.2.2 k ≠ .I ∧ P k ≠ .I ∧
        edgePauliTerm e.1 t.2.1 t.2.2 k ≠ P k
      let fR : Fin 2 → Prop := fun i ↦ ![t.2.1, t.2.2] i ≠ .I ∧
        ![P ⟨e.1, Nat.lt_of_succ_lt e.2⟩, P ⟨e.1 + 1, e.2⟩] i ≠ .I ∧
        ![t.2.1, t.2.2] i ≠ ![P ⟨e.1, Nat.lt_of_succ_lt e.2⟩, P ⟨e.1 + 1, e.2⟩] i
      have hcard : (Finset.univ.filter fL).card = (Finset.univ.filter fR).card := by
        refine Finset.card_bij (fun k _ ↦ if (k : ℕ) = e.1 then 0 else 1) ?_ ?_ ?_
        · intro k hk
          replace hk := (Finset.mem_filter.mp hk).2
          dsimp only [fL, edgePauliTerm] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases h0 : (k : ℕ) = e.1
          · simp only [h0, ↓reduceIte] at hk ⊢
            have hk0 : (⟨e.1, Nat.lt_of_succ_lt e.2⟩ : Fin N) = k := Fin.ext h0.symm
            exact ⟨hk.1, hk0 ▸ hk.2.1, hk0 ▸ hk.2.2⟩
          · have h1 : (k : ℕ) = e.1 + 1 := by
              by_contra hne; simp [h0, hne] at hk
            simp only [h0, ↓reduceIte] at hk ⊢
            simp only [h1, ↓reduceIte] at hk
            have hk1 : (⟨e.1 + 1, e.2⟩ : Fin N) = k := Fin.ext h1.symm
            exact ⟨hk.1, hk1 ▸ hk.2.1, hk1 ▸ hk.2.2⟩
        · intro a ha b hb hab
          replace ha := (Finset.mem_filter.mp ha).2
          replace hb := (Finset.mem_filter.mp hb).2
          dsimp only [fL, edgePauliTerm] at ha hb
          by_cases ha0 : (a : ℕ) = e.1 <;> by_cases hb0 : (b : ℕ) = e.1
          · exact Fin.ext (ha0.trans hb0.symm)
          · simp only [ha0, hb0, ↓reduceIte] at hab; exact absurd hab (by decide)
          · simp only [ha0, hb0, ↓reduceIte] at hab; exact absurd hab (by decide)
          · have ha1 : (a : ℕ) = e.1 + 1 := by by_contra hne; simp [ha0, hne] at ha
            have hb1 : (b : ℕ) = e.1 + 1 := by by_contra hne; simp [hb0, hne] at hb
            exact Fin.ext (ha1.trans hb1.symm)
        · intro i hi
          replace hi := (Finset.mem_filter.mp hi).2
          dsimp only [fR] at hi
          fin_cases i
          · refine ⟨⟨e.1, Nat.lt_of_succ_lt e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by simp⟩
            simpa [fL, edgePauliTerm] using hi
          · refine ⟨⟨e.1 + 1, e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            simpa [fL, edgePauliTerm] using hi
      rw [hcard]
    simp [hcomm]

/-- Brickwork alternating CNOT gate sequence of depth `2 * d` (`d` even+odd cycles). -/
noncomputable def brickworkGateSeq (N : ℕ) :
    ∀ (d : ℕ), Fin (2 * d) → Matrix.unitaryGroup (Fin N → Fin 2) ℂ
  | 0 => Fin.elim0
  | _ + 1 => fun l ↦ if l.val % 2 = 0
      then ⟨evenBrickworkCNOT N, evenBrickworkCNOT_mem_unitaryGroup N⟩
      else ⟨oddBrickworkCNOT N, oddBrickworkCNOT_mem_unitaryGroup N⟩

theorem brickworkGateSeq_apply (N : ℕ) :
    ∀ (d : ℕ) (l : Fin (2 * d)),
      (brickworkGateSeq N d l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) =
        if l.val % 2 = 0 then evenBrickworkCNOT N else oddBrickworkCNOT N
  | 0, l => Fin.elim0 l
  | _ + 1, l => by
    dsimp [brickworkGateSeq]
    split_ifs <;> rfl

/-- Brickwork alternating Pauli-Lindblad noise sequence across `2 * d` layers plus readout. -/
noncomputable def brickworkNoiseSeq (N d : ℕ)
    (siteNoise : Fin (2 * d + 1) → Fin N → List (ℝ × PauliOp))
    (edgeNoise : Fin (2 * d) → ℕ → List (ℝ × PauliOp × PauliOp)) :
    Fin (2 * d + 1) → List (ℝ × PauliString N) :=
  fun l ↦ if hl : (l : ℕ) < 2 * d then
    brickworkLayerNoise N (siteNoise l)
      (if (l : ℕ) % 2 = 0 then evenEdges N else oddEdges N)
      (edgeNoise ⟨l.val, hl⟩)
  else
    (List.finRange N).flatMap fun j ↦ (siteNoise l j).map fun t ↦ (t.1, singleSitePauli j t.2)

private noncomputable def siteNoiseDiag {N : ℕ} (s : Fin N → List (ℝ × PauliOp)) :
    Fin N → Matrix PauliOp PauliOp ℂ :=
  fun j q p ↦ if q = p then
    (pauliLindbladDamping ((s j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2)) (fun _ ↦ p) : ℂ) else 0

private noncomputable def twirlMat (N : ℕ) : Fin N → Matrix PauliOp PauliOp ℂ :=
  fun _ q p ↦ (singleQubitTwirlTransfer q p : ℂ)

private noncomputable def edgeTransferList (N : ℕ) (edges : List { j : ℕ // j + 1 < N })
    (edgeNoise : ℕ → List (ℝ × PauliOp × PauliOp)) :
    List (Σ j : ℕ, PLift (j + 1 < N) × (PauliOp × PauliOp → PauliOp × PauliOp → ℂ)) :=
  edges.map fun e ↦ ⟨e.1, ⟨⟨e.2⟩, fun r p ↦
    if r = cnotPair p then
      (pauliLindbladDamping ((edgeNoise e.1).map fun t ↦ (t.1, ![t.2.1, t.2.2])) ![p.1, p.2] : ℂ)
    else 0⟩⟩

/-- Explicit `PauliMPS` construction of noisy brickwork shallow-shadow Pauli weights (Section 3.2
`main.tex:278`, Algorithm 1 `main.tex:293`, Appendix C.2 `main.tex:697-723`, Eqs. (38)--(41)) by
applying `d` alternating even/odd transfer cycles starting from `allIZ`. -/
noncomputable def brickworkNoisyPauliMPS (N : ℕ) :
    ∀ (d : ℕ), (Fin (2 * d + 1) → Fin N → List (ℝ × PauliOp)) →
      (Fin (2 * d) → ℕ → List (ℝ × PauliOp × PauliOp)) →
      (Σ χ : Fin (N + 1) → ℕ, PauliMPS N χ)
  | 0, siteNoise, _ =>
      let s0 := (PauliMPS.allIZ N).applySingleSiteTransfer (siteNoiseDiag (siteNoise 0))
      ⟨_, s0.applySingleSiteTransfer (twirlMat N)⟩
  | d + 1, siteNoise, edgeNoise =>
      let prev := brickworkNoisyPauliMPS N d
        (fun l ↦ siteNoise l.succ.succ) (fun l ↦ edgeNoise l.succ.succ)
      let afterOdd := PauliMPS.applyDisjointTwoSiteList
        (edgeTransferList N (oddEdges N) (edgeNoise 1)) prev
      let oddTwirl : PauliMPS N afterOdd.1 :=
        (afterOdd.2.applySingleSiteTransfer (siteNoiseDiag (siteNoise 1))).applySingleSiteTransfer
          (twirlMat N)
      let afterEven := PauliMPS.applyDisjointTwoSiteList
        (edgeTransferList N (evenEdges N) (edgeNoise 0)) ⟨afterOdd.1, oddTwirl⟩
      ⟨afterEven.1,
        (afterEven.2.applySingleSiteTransfer (siteNoiseDiag (siteNoise 0))).applySingleSiteTransfer
          (twirlMat N)⟩

/-- Every bond dimension of `brickworkNoisyPauliMPS N d siteNoise edgeNoise` is at most `16 ^ d`,
giving an $\exp(\mathcal{O}(d))$ representation in circuit depth (`main.tex:278`). -/
theorem brickworkNoisyPauliMPS_bondDim_le :
    ∀ (N d : ℕ) (siteNoise : Fin (2 * d + 1) → Fin N → List (ℝ × PauliOp))
      (edgeNoise : Fin (2 * d) → ℕ → List (ℝ × PauliOp × PauliOp)) (k : Fin (N + 1)),
      (brickworkNoisyPauliMPS N d siteNoise edgeNoise).1 k ≤ 16 ^ d
  | _, 0, _, _, _ => by simp [brickworkNoisyPauliMPS]
  | N, d + 1, siteNoise, edgeNoise, k => by
    have ih := brickworkNoisyPauliMPS_bondDim_le N d
      (fun l ↦ siteNoise l.succ.succ) (fun l ↦ edgeNoise l.succ.succ) k
    dsimp [brickworkNoisyPauliMPS]
    have hpwE : (edgeTransferList N (evenEdges N) (edgeNoise 0)).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (evenEdges_pairwise N)
    have hpwO : (edgeTransferList N (oddEdges N) (edgeNoise 1)).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (oddEdges_pairwise N)
    rw [applyDisjointTwoSiteList_bondDim _ _ k hpwE, applyDisjointTwoSiteList_bondDim _ _ k hpwO]
    split_ifs with hE hO
    · exfalso
      rcases hE with ⟨_, hm1, hek1⟩
      rcases List.mem_map.mp hm1 with ⟨e1, he1, rfl⟩
      rcases hO with ⟨_, hm2, hek2⟩
      rcases List.mem_map.mp hm2 with ⟨e2, he2, rfl⟩
      have h1 := evenEdges_even N e1 he1
      have h2 := oddEdges_odd N e2 he2
      dsimp only at hek1 hek2; omega
    · calc _ * 16 ≤ 16 ^ d * 16 := Nat.mul_le_mul_right 16 ih
        _ = 16 ^ (d + 1) := (pow_succ 16 d).symm
    · calc _ * 16 ≤ 16 ^ d * 16 := Nat.mul_le_mul_right 16 ih
        _ = 16 ^ (d + 1) := (pow_succ 16 d).symm
    · exact ih.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d))

private lemma foldr_evenEdges_eq : ∀ (N : ℕ) (P : PauliString N),
    (evenEdges N).foldr (fun e Q ↦ updateTwo Q e.1
      (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).1
      (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).2) P =
      evenBrickworkPauliPerm N P
  | 0, P => (evenBrickworkPauliPerm_zero P).symm
  | 1, P => (evenBrickworkPauliPerm_one P).symm
  | N + 2, P => by
    rw [evenEdges, List.foldr_cons]
    have hsub : ((evenEdges N).map fun e : { j : ℕ // j + 1 < N } ↦
        (⟨e.1 + 2, by omega⟩ : { j : ℕ // j + 1 < N + 2 })).foldr (fun e Q ↦ updateTwo Q e.1
          (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).1
          (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).2) P =
        Fin.cons (P 0) (Fin.cons (P 1) (evenBrickworkPauliPerm N (fun j ↦ P j.succ.succ))) := by
      have ih := foldr_evenEdges_eq N (fun j ↦ P j.succ.succ)
      rw [← ih]; clear ih
      generalize evenEdges N = l
      induction l with
      | nil =>
        ext k; cases k using Fin.cases with
        | zero => rfl
        | succ k' => cases k' using Fin.cases <;> rfl
      | cons e t iht =>
        simp only [List.map_cons, List.foldr_cons, iht]
        set R := t.foldr (fun e Q ↦ updateTwo Q e.1
          (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).1
          (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).2)
          (fun j ↦ P j.succ.succ)
        have h0 : (Fin.cons (P 0) (Fin.cons (P 1) R) : PauliString (N + 2))
            ⟨e.1 + 2, Nat.add_lt_add_right (Nat.lt_of_succ_lt e.2) 2⟩ =
            R ⟨e.1, Nat.lt_of_succ_lt e.2⟩ := by
          rw [show (⟨e.1 + 2, _⟩ : Fin (N + 2)) =
            (⟨e.1, Nat.lt_of_succ_lt e.2⟩ : Fin N).succ.succ from rfl,
            Fin.cons_succ, Fin.cons_succ]
        have h1 : (Fin.cons (P 0) (Fin.cons (P 1) R) : PauliString (N + 2))
            ⟨e.1 + 2 + 1, Nat.succ_lt_succ (Nat.add_lt_add_right e.2 1)⟩ =
            R ⟨e.1 + 1, e.2⟩ := by
          rw [show (⟨e.1 + 2 + 1, _⟩ : Fin (N + 2)) =
            (⟨e.1 + 1, e.2⟩ : Fin N).succ.succ from rfl,
            Fin.cons_succ, Fin.cons_succ]
        rw [h0, h1]
        ext k; cases k using Fin.cases with
        | zero => simp
        | succ k' => cases k' using Fin.cases with
          | zero => simp
          | succ k'' =>
            by_cases hk1 : (k'' : ℕ) = e.1
            · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk1, ↓reduceIte]
            · by_cases hk2 : (k'' : ℕ) = e.1 + 1
              · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk2]
                have hne1 : e.1 + 1 ≠ e.1 := by omega
                have hne2 : e.1 + 1 + 1 + 1 ≠ e.1 + 2 := by omega
                simp only [hne1, hne2, ↓reduceIte]
              · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk1, hk2]
                have hne1 : (k'' : ℕ) + 1 + 1 ≠ e.1 + 2 := by omega
                have hne2 : (k'' : ℕ) + 1 + 1 ≠ e.1 + 2 + 1 := by omega
                simp only [hne1, hne2, ↓reduceIte]
    rw [hsub]; ext k; cases k using Fin.cases with
    | zero => simp [evenBrickworkPauliPerm_succ_succ, cnotPair]
    | succ k' => cases k' using Fin.cases with
      | zero => simp [evenBrickworkPauliPerm_succ_succ, cnotPair]
      | succ k'' => simp [evenBrickworkPauliPerm_succ_succ]

private lemma foldr_oddEdges_eq (N : ℕ) (P : PauliString N) :
    (oddEdges N).foldr (fun e Q ↦ updateTwo Q e.1
      (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).1
      (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).2) P =
      oddBrickworkPauliPerm N P := by
  cases N with
  | zero => exact (oddBrickworkPauliPerm_zero P).symm
  | succ N =>
    rw [oddEdges, oddBrickworkPauliPerm_succ]
    rw [← foldr_evenEdges_eq N (Fin.tail P)]
    generalize evenEdges N = l
    induction l with
    | nil =>
      ext k; cases k using Fin.cases with
      | zero => rfl
      | succ k' => simp [Fin.tail]
    | cons e t iht =>
      simp only [List.map_cons, List.foldr_cons, iht]
      set R := t.foldr (fun e Q ↦ updateTwo Q e.1
        (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).1
        (cnotPair (Q ⟨e.1, Nat.lt_of_succ_lt e.2⟩, Q ⟨e.1 + 1, e.2⟩)).2) (Fin.tail P)
      have h0 : (Fin.cons (P 0) R : PauliString (N + 1))
          ⟨e.1 + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt e.2)⟩ =
          R ⟨e.1, Nat.lt_of_succ_lt e.2⟩ := by
        rw [show (⟨e.1 + 1, _⟩ : Fin (N + 1)) =
          (⟨e.1, Nat.lt_of_succ_lt e.2⟩ : Fin N).succ from rfl, Fin.cons_succ]
      have h1 : (Fin.cons (P 0) R : PauliString (N + 1))
          ⟨e.1 + 1 + 1, Nat.succ_lt_succ e.2⟩ = R ⟨e.1 + 1, e.2⟩ := by
        rw [show (⟨e.1 + 1 + 1, _⟩ : Fin (N + 1)) =
          (⟨e.1 + 1, e.2⟩ : Fin N).succ from rfl, Fin.cons_succ]
      rw [h0, h1]
      ext k; cases k using Fin.cases with
      | zero => simp
      | succ k' =>
        by_cases hk1 : (k' : ℕ) = e.1
        · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk1, ↓reduceIte]
        · by_cases hk2 : (k' : ℕ) = e.1 + 1
          · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk2]
            have hne1 : e.1 + 1 ≠ e.1 := by omega
            have hne2 : e.1 + 1 + 1 ≠ e.1 + 1 := by omega
            simp only [hne1, hne2, ↓reduceIte]
          · simp only [Fin.cons_succ, updateTwo_apply, Fin.val_succ, hk1, hk2]
            have hne1 : (k' : ℕ) + 1 ≠ e.1 + 1 := by omega
            have hne2 : (k' : ℕ) + 1 ≠ e.1 + 1 + 1 := by omega
            simp only [hne1, hne2, ↓reduceIte]

private lemma ofReal_list_prod (l : List ℝ) : (l.prod : ℂ) = (l.map Complex.ofReal).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Exact MPS evaluation equality (`main.tex:278, 293, 697-723`, Eqs. (38)--(41)):
`(brickworkNoisyPauliMPS N d siteNoise edgeNoise).2.eval P` equals the Pauli weight of the
depth-`2 * d` noisy alternating brickwork ensemble. -/
theorem brickworkNoisyPauliMPS_eval :
    ∀ (N d : ℕ) (siteNoise : Fin (2 * d + 1) → Fin N → List (ℝ × PauliOp))
      (edgeNoise : Fin (2 * d) → ℕ → List (ℝ × PauliOp × PauliOp)) (P : PauliString N),
      (brickworkNoisyPauliMPS N d siteNoise edgeNoise).2.eval P =
        (shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
          (brickworkNoiseSeq N d siteNoise edgeNoise)).pauliWeight P
  | N, 0, siteNoise, edgeNoise, P => by
    rw [brickworkNoisyPauliMPS, PauliMPS.applySingleSiteTransfer_eval,
      shallowTwirledNoisyEnsemble_pauliWeight_zero]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [PauliMPS.applySingleSiteTransfer_eval]
    have hdiag : ∀ R : PauliString N,
        (∏ j : Fin N, siteNoiseDiag (siteNoise 0) j (R j) (Q j)) =
          if R = Q then (pauliLindbladDamping
            (brickworkNoiseSeq N 0 siteNoise edgeNoise 0) Q : ℂ) else 0 := by
      intro R; by_cases hRQ : R = Q
      · subst hRQ; simp only [↓reduceIte, siteNoiseDiag]
        have hnil : brickworkNoiseSeq N 0 siteNoise edgeNoise 0 =
            brickworkLayerNoise N (siteNoise 0) [] (fun _ ↦ []) := by
          simp [brickworkNoiseSeq, brickworkLayerNoise]
        rw [hnil, pauliLindbladDamping_brickworkLayerNoise]
        simp [Complex.ofReal_prod]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hRQ
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRQ)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [siteNoiseDiag, hj])
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PauliMPS.allIZ_eval, twirlMat, twirlTransitionProb_def, Complex.ofReal_prod]
  | N, d + 1, siteNoise, edgeNoise, P => by
    have ih := brickworkNoisyPauliMPS_eval N d
      (fun l ↦ siteNoise l.succ.succ) (fun l ↦ edgeNoise l.succ.succ)
    have htail_gate2 : (fun l : Fin (2 * d) ↦ (fun l' : Fin (2 * d + 1) ↦
        brickworkGateSeq N (d + 1) l'.succ) l.succ) = brickworkGateSeq N d := by
      funext l
      cases d with
      | zero => exact Fin.elim0 l
      | succ d' =>
        dsimp only [brickworkGateSeq]
        have hmod : (l.succ.succ.val % 2 = 0) ↔ (l.val % 2 = 0) := by
          simp only [Fin.val_succ]; omega
        exact ite_congr (propext hmod) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have htail_noise2 : (fun l : Fin (2 * d + 1) ↦
        brickworkNoiseSeq N (d + 1) siteNoise edgeNoise l.succ.succ) =
        brickworkNoiseSeq N d (fun l ↦ siteNoise l.succ.succ) (fun l ↦ edgeNoise l.succ.succ) := by
      funext l
      dsimp only [brickworkNoiseSeq]
      by_cases hl : (l : ℕ) < 2 * d
      · have hl' : (l.succ.succ : ℕ) < 2 * (d + 1) := by simp only [Fin.val_succ]; omega
        rw [dite_eq_left hl', dite_eq_left hl]
        have hmod : (l.succ.succ : ℕ) % 2 = (l : ℕ) % 2 := by simp only [Fin.val_succ]; omega
        rw [hmod]; rfl
      · have hl' : ¬(l.succ.succ : ℕ) < 2 * (d + 1) := by simp only [Fin.val_succ]; omega
        rw [dite_eq_right hl', dite_eq_right hl]
    have hperm0 : IsPauliPermGate
        ((brickworkGateSeq N (d + 1) 0 : Matrix.unitaryGroup _ ℂ) :
          Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
        (evenBrickworkPauliPerm N) := by
      simpa [brickworkGateSeq] using isPauliPermGate_evenBrickworkCNOT N
    have hperm1 : IsPauliPermGate
        (((fun l : Fin (2 * d + 1) ↦ brickworkGateSeq N (d + 1) l.succ) 0 :
          Matrix.unitaryGroup _ ℂ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
        (oddBrickworkPauliPerm N) := by
      simpa [brickworkGateSeq] using isPauliPermGate_oddBrickworkCNOT N
    have hsucc1 := shallowTwirledNoisyEnsemble_pauliWeight_succ (L := 2 * d + 1)
      (brickworkGateSeq N (d + 1)) (evenBrickworkPauliPerm N) hperm0
      (brickworkNoiseSeq N (d + 1) siteNoise edgeNoise) P
    change _ = (shallowTwirledNoisyEnsemble N ((2 * d + 1) + 1)
      (brickworkGateSeq N (d + 1)) (brickworkNoiseSeq N (d + 1) siteNoise edgeNoise)).pauliWeight P
    rw [hsucc1]
    simp_rw [shallowTwirledNoisyEnsemble_pauliWeight_succ (L := 2 * d)
      (fun l : Fin (2 * d + 1) ↦ brickworkGateSeq N (d + 1) l.succ)
      (oddBrickworkPauliPerm N) hperm1]
    have hrew : (fun l : Fin (2 * d + 1) ↦ (fun l' : Fin (2 * d + 2) ↦
          brickworkNoiseSeq N (d + 1) siteNoise edgeNoise l'.succ) l.succ) =
        brickworkNoiseSeq N d (fun l ↦ siteNoise l.succ.succ) (fun l ↦ edgeNoise l.succ.succ) :=
      htail_noise2
    simp_rw [htail_gate2, hrew, ← ih]
    dsimp only [brickworkNoisyPauliMPS]
    rw [PauliMPS.applySingleSiteTransfer_eval]
    refine Finset.sum_congr rfl fun Q₀ _ ↦ ?_
    simp only [twirlMat, twirlTransitionProb_def, Complex.ofReal_prod]
    congr 1
    rw [PauliMPS.applySingleSiteTransfer_eval]
    have hstep0 : ∀ R : PauliString N,
        (∏ j : Fin N, siteNoiseDiag (siteNoise 0) j (R j) (Q₀ j)) =
          if R = Q₀ then ∏ j : Fin N,
            (pauliLindbladDamping ((siteNoise 0 j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2))
              (fun _ ↦ Q₀ j) : ℂ)
          else 0 := by
      intro R; by_cases hRQ : R = Q₀
      · subst hRQ; simp [siteNoiseDiag]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hRQ
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRQ)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [siteNoiseDiag, hj])
    simp only [hstep0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [applyDisjointTwoSiteList_det_eval (edgeTransferList N (evenEdges N) (edgeNoise 0))
      (fun j p ↦ (pauliLindbladDamping ((edgeNoise 0 j).map fun t ↦ (t.1, ![t.2.1, t.2.2]))
        ![p.1, p.2] : ℂ))
      (fun a ha r p ↦ by
        simp only [edgeTransferList, List.mem_map] at ha
        rcases ha with ⟨e, _, rfl⟩; rfl)
      (List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (evenEdges_pairwise N))]
    have hfoldE : ((edgeTransferList N (evenEdges N) (edgeNoise 0)).foldr (fun a Q ↦ updateTwo Q a.1
        (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).1
        (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).2) Q₀) =
        evenBrickworkPauliPerm N Q₀ := by
      rw [edgeTransferList, List.foldr_map]
      exact foldr_evenEdges_eq N Q₀
    rw [hfoldE]
    have hnoise0 : (pauliLindbladDamping
        (brickworkNoiseSeq N (d + 1) siteNoise edgeNoise 0) Q₀ : ℂ) =
        (∏ j : Fin N, (pauliLindbladDamping
          ((siteNoise 0 j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2)) (fun _ ↦ Q₀ j) : ℂ)) *
        (List.map (fun a ↦ (pauliLindbladDamping
          ((edgeNoise 0 a.1).map fun t ↦ (t.1, ![t.2.1, t.2.2]))
          ![Q₀ ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q₀ ⟨a.1 + 1, a.2.1.down⟩] : ℂ))
          (edgeTransferList N (evenEdges N) (edgeNoise 0))).prod := by
      have hb : brickworkNoiseSeq N (d + 1) siteNoise edgeNoise 0 =
          brickworkLayerNoise N (siteNoise 0) (evenEdges N) (edgeNoise 0) := by
        simp [brickworkNoiseSeq]
      rw [hb, pauliLindbladDamping_brickworkLayerNoise, Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1; rw [edgeTransferList, ofReal_list_prod, List.map_map, List.map_map]; rfl
    rw [hnoise0, mul_assoc]; congr 1; congr 1
    rw [PauliMPS.applySingleSiteTransfer_eval]
    refine Finset.sum_congr rfl fun Q₁ _ ↦ ?_
    simp only [twirlMat]
    congr 1
    rw [PauliMPS.applySingleSiteTransfer_eval]
    have hstep1 : ∀ R : PauliString N,
        (∏ j : Fin N, siteNoiseDiag (siteNoise 1) j (R j) (Q₁ j)) =
          if R = Q₁ then ∏ j : Fin N,
            (pauliLindbladDamping ((siteNoise 1 j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2))
              (fun _ ↦ Q₁ j) : ℂ)
          else 0 := by
      intro R; by_cases hRQ : R = Q₁
      · subst hRQ; simp [siteNoiseDiag]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hRQ
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRQ)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [siteNoiseDiag, hj])
    simp only [hstep1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [applyDisjointTwoSiteList_det_eval (edgeTransferList N (oddEdges N) (edgeNoise 1))
      (fun j p ↦ (pauliLindbladDamping ((edgeNoise 1 j).map fun t ↦ (t.1, ![t.2.1, t.2.2]))
        ![p.1, p.2] : ℂ))
      (fun a ha r p ↦ by
        simp only [edgeTransferList, List.mem_map] at ha
        rcases ha with ⟨e, _, rfl⟩; rfl)
      (List.Pairwise.map _ (fun a b hab ↦ by dsimp only; omega) (oddEdges_pairwise N))]
    have hfoldO : ((edgeTransferList N (oddEdges N) (edgeNoise 1)).foldr (fun a Q ↦ updateTwo Q a.1
        (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).1
        (cnotPair (Q ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q ⟨a.1 + 1, a.2.1.down⟩)).2) Q₁) =
        oddBrickworkPauliPerm N Q₁ := by
      rw [edgeTransferList, List.foldr_map]
      exact foldr_oddEdges_eq N Q₁
    rw [hfoldO]
    have hnoise1 : (pauliLindbladDamping
        (brickworkNoiseSeq N (d + 1) siteNoise edgeNoise (Fin.succ 0)) Q₁ : ℂ) =
        (∏ j : Fin N, (pauliLindbladDamping
          ((siteNoise 1 j).map fun t ↦ (t.1, fun _ : Fin 1 ↦ t.2)) (fun _ ↦ Q₁ j) : ℂ)) *
        (List.map (fun a ↦ (pauliLindbladDamping
          ((edgeNoise 1 a.1).map fun t ↦ (t.1, ![t.2.1, t.2.2]))
          ![Q₁ ⟨a.1, Nat.lt_of_succ_lt a.2.1.down⟩, Q₁ ⟨a.1 + 1, a.2.1.down⟩] : ℂ))
          (edgeTransferList N (oddEdges N) (edgeNoise 1))).prod := by
      have hb : brickworkNoiseSeq N (d + 1) siteNoise edgeNoise (Fin.succ 0) =
          brickworkLayerNoise N (siteNoise 1) (oddEdges N) (edgeNoise 1) := by
        dsimp only [brickworkNoiseSeq]
        have hl : ((Fin.succ 0 : Fin (2 * (d + 1) + 1)) : ℕ) < 2 * (d + 1) := by
          rw [Fin.val_succ, Fin.val_zero]; omega
        rw [dite_eq_left hl]
        have hmod : ((Fin.succ 0 : Fin (2 * (d + 1) + 1)) : ℕ) % 2 ≠ 0 := by
          rw [Fin.val_succ, Fin.val_zero]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
        have h1 : (Fin.succ 0 : Fin (2 * (d + 1) + 1)) = 1 :=
          Fin.ext (by rw [Fin.val_succ, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
        have h2 : (⟨(Fin.succ 0 : Fin (2 * (d + 1) + 1)).val, hl⟩ : Fin (2 * (d + 1))) = 1 :=
          Fin.ext (by rw [Fin.val_succ, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
        rw [h2, h1]
      rw [hb, pauliLindbladDamping_brickworkLayerNoise, Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1; rw [edgeTransferList, ofReal_list_prod, List.map_map, List.map_map]; rfl
    rw [hnoise1]; ring

end Papers.arxiv_2402_17911
