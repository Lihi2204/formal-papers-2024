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

public import Papers.arxiv_2410_23358.SimplyLacedStarSupernova

/-!
# Simply-Laced Supernova Graph Enumeration, Lemma 9, Corollary 10, and Tables 3–4 (§4)

This module completes the formalization of §4 (`\label{sn: counting supernovas}`,
`lines 1197–1372`) of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs*
(`arXiv:2410.23358v3`):

1. **Star-shaped simply-laced supernova graphs (`N2`) & Lemma 9 (`lemma9_N2_star_shaped_count`)**:
   proves that for every $n \ge 2$, the number $N_2(n)$ of isomorphism classes of star-shaped
   simply-laced supernova graphs with $n$ nodes satisfies
   $$N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor.$$
2. **Non-star core uniqueness (`equippedIso_of_nonStar_supernovaIso`) & Corollary 10
   (`corollary10_sigma_one_eq`)**: proves that non-star-shaped simply-laced supernova graphs have
   a uniquely determined core (characterized intrinsically by vertices lying on a cycle), giving
   $$\sigma(1, n) = \psi(2, n) - N_1(n) + N_2(n) = \psi(2, n) + 1 - \theta(n - 2).$$
3. **Tables 3 & 4 (`table3_rows_one_to_three`, `table4_simply_laced_supernovas`)** and the $17$
   non-Dynkin simple supernova graphs with $3, 4$, or $5$ nodes (`counting.tex:1362–1372`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Star-shaped simply-laced supernova graphs and Lemma 9 (`counting.tex:1206, 1244–1257`) -/

/-- $N_2(n)$: the number of isomorphism classes of star-shaped simply-laced supernova graphs
with $n$ nodes (`counting.tex:1206, 1244–1249`). -/
noncomputable def N2 (n : ℕ) : ℕ :=
  Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧
      IsStarShapedTree S.supportSimpleGraph}

/-- Definitional unfolding of `N2`. -/
theorem N2_def (n : ℕ) :
    N2 n = Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
      ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧
        IsStarShapedTree S.supportSimpleGraph} := rfl

private theorem exists_path_iso_of_deg_le_two {n : ℕ} (hn : 2 ≤ n) (S : FissionGraph)
    (hV : Nat.card S.V = n) (hm : S.maxMult = 1)
    (htree : S.supportSimpleGraph.IsTree)
    (hdeg_all : ∀ v : S.V, Nat.card (S.supportSimpleGraph.neighborSet v) ≤ 2) :
    Nonempty (S.Iso (pathFissionGraph n)) := by
  let _ := Fintype.ofFinite S.V
  have hcardV : Fintype.card S.V = n := by
    rw [← Nat.card_eq_fintype_card]; exact hV
  obtain ⟨v₀, hdeg₀⟩ := exists_endpoint_of_deg_le_two htree.isAcyclic htree.connected (by omega)
  have hpos₀ := card_neighborSet_pos_of_connected htree.connected (by omega) v₀
  obtain ⟨⟨v₁, h01⟩⟩ : Nonempty (S.supportSimpleGraph.neighborSet v₀) :=
    (Nat.card_pos_iff.mp (by omega)).1
  let m := armEnd htree.isAcyclic h01
  have hnext : ∀ j < m, armHasNext S.supportSimpleGraph v₀ v₁ j :=
    fun j hj ↦ armEnd_hasNext_of_lt htree.isAcyclic h01 hj
  have hstop : ¬ armHasNext S.supportSimpleGraph v₀ v₁ m := armEnd_not_hasNext htree.isAcyclic h01
  have hinj_arm := armVert_inj htree.isAcyclic h01 hnext
  have hadj_arm : ∀ (r : ℕ), r ≤ m →
      S.supportSimpleGraph.Adj (armVert S.supportSimpleGraph v₀ v₁ r)
        (armVert S.supportSimpleGraph v₀ v₁ (r + 1)) :=
    fun _ hr ↦ armVert_adj_of_le h01 hnext hr
  have hwalk : ∀ {a b : S.V} (p : S.supportSimpleGraph.Walk a b) {r : ℕ},
      r ≤ m + 1 → armVert S.supportSimpleGraph v₀ v₁ r = a →
      ∃ r' ≤ m + 1, armVert S.supportSimpleGraph v₀ v₁ r' = b := by
    intro a b p
    induction p with
    | nil => intro r hr ha; exact ⟨r, hr, ha⟩
    | @cons a u b hadj p' ih =>
      intro r hr ha
      subst ha
      rcases r with _ | r₀
      · have hu1 : u = armVert S.supportSimpleGraph v₀ v₁ 1 :=
          neighborSet_eq_single_of_card_le_one h01 hdeg₀ u hadj
        exact ih (by omega) hu1.symm
      · rcases arm_neighbor_cases h01 hnext hstop (fun r _ ↦ hdeg_all _) (by omega : r₀ ≤ m)
            u hadj with hprev | ⟨hrm, hnext_u⟩
        · exact ih (by omega) hprev.symm
        · exact ih (by omega) hnext_u.symm
  have hreach : ∀ x : S.V, ∃ r ≤ m + 1, armVert S.supportSimpleGraph v₀ v₁ r = x := by
    intro x
    obtain ⟨p⟩ := htree.connected v₀ x
    exact hwalk p (Nat.zero_le _) rfl
  let f : Fin (m + 2) → S.V := fun i ↦ armVert S.supportSimpleGraph v₀ v₁ i.val
  have hf_inj : Function.Injective f :=
    fun i j e ↦ Fin.ext (hinj_arm i.val j.val (by omega) (by omega) e)
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨r, hr, hrx⟩ := hreach x
    exact ⟨⟨r, by omega⟩, hrx⟩
  let eFin : Fin (m + 2) ≃ S.V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm2 : m + 2 = n := by
    rw [← hcardV, ← Fintype.card_fin (m + 2)]
    exact Fintype.card_congr eFin
  let e : S.V ≃ Fin n := eFin.symm.trans (finCongr hm2)
  have he_symm_val : ∀ k : Fin n, e.symm k = armVert S.supportSimpleGraph v₀ v₁ k.val := by
    intro k
    dsimp only [e, Equiv.symm_trans_apply, Equiv.symm_symm]
    rfl
  refine ⟨fissionGraphIso_of_maxMult_eq_one (by omega)
    (((pathFissionGraph n).maxMult_le_iff 1).mpr fun i j ↦ by
      change (if _ then 1 else 0) ≤ 1; split_ifs <;> omega) e ?_⟩
  intro x y
  have hx : x = armVert S.supportSimpleGraph v₀ v₁ (e x).val := by
    rw [← he_symm_val, Equiv.symm_apply_apply]
  have hy : y = armVert S.supportSimpleGraph v₀ v₁ (e y).val := by
    rw [← he_symm_val, Equiv.symm_apply_apply]
  have hadj_path : (pathFissionGraph n).supportSimpleGraph.Adj (e x) (e y) ↔
      (e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val := by
    change 0 < (if (e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val then 1 else 0) ↔ _
    split_ifs with h
    · simp only [h, Nat.zero_lt_one]
    · simp only [h, Nat.lt_irrefl]
  refine Iff.trans ?_ hadj_path.symm
  constructor
  · intro hadj_xy
    rw [hx, hy] at hadj_xy
    rcases eq_or_ne (e x).val 0 with hx0 | hxpos
    · rw [hx0] at hadj_xy
      have hy1 : armVert S.supportSimpleGraph v₀ v₁ (e y).val =
          armVert S.supportSimpleGraph v₀ v₁ 1 :=
        neighborSet_eq_single_of_card_le_one h01 hdeg₀ _ hadj_xy
      have hy_val : (e y).val = 1 :=
        hinj_arm (e y).val 1 (by omega) (by omega) hy1
      exact Or.inl (by omega)
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀, (e x).val = r₀ + 1 := ⟨(e x).val - 1, by omega⟩
      rw [hr₀] at hadj_xy
      rcases arm_neighbor_cases h01 hnext hstop (fun r _ ↦ hdeg_all _) (by omega : r₀ ≤ m)
          _ hadj_xy with hprev | ⟨hrm, hnext_y⟩
      · have hy_val : (e y).val = r₀ := hinj_arm (e y).val r₀ (by omega) (by omega) hprev
        exact Or.inr (by omega)
      · have hy_val : (e y).val = r₀ + 2 :=
          hinj_arm (e y).val (r₀ + 2) (by omega) (by omega) hnext_y
        exact Or.inl (by omega)
  · rintro (h1 | h2)
    · rw [hx, hy, ← h1]
      exact hadj_arm (e x).val (by omega)
    · rw [hx, hy, ← h2]
      exact (hadj_arm (e y).val (by omega)).symm

private theorem map_val_posListOfSorted' (s : List ℕ) (hx : ∀ x ∈ s, 0 < x) :
    (posListOfSorted s hx).map PNat.val = s := by
  induction s with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) (ih _)

private theorem list_perm_equiv_fin {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | x :: l₁, _ :: l₂, .cons _ h => by
    obtain ⟨e, he⟩ := list_perm_equiv_fin h
    refine ⟨{ toFun := Fin.cases 0 fun j ↦ (e j).succ
              invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
              left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
              right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i },
      fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | y :: x :: l, _ :: _ :: _, .swap _ _ _ =>
    ⟨{ toFun := fun ⟨i, hi⟩ ↦ match i with
         | 0 => ⟨1, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | 1 => ⟨0, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | k + 2 => ⟨k + 2, hi⟩
       invFun := fun ⟨i, hi⟩ ↦ match i with
         | 0 => ⟨1, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | 1 => ⟨0, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | k + 2 => ⟨k + 2, hi⟩
       left_inv := fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | k <;> rfl
       right_inv := fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | k <;> rfl },
      fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | k <;> rfl⟩
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := list_perm_equiv_fin h₁
    obtain ⟨e₂, he₂⟩ := list_perm_equiv_fin h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem walk_append_snd {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) (hne : u ≠ v) :
    (p.append q).snd = p.snd := by
  rcases p with _ | @⟨_, _, _, _, _⟩
  · exact absurd rfl hne
  · simp [SimpleGraph.Walk.snd]

private theorem armWalkFrom_zero_snd {V : Type*} {G : SimpleGraph V} {prev₀ cur₀ : V}
    (h01 : G.Adj prev₀ cur₀) {k : ℕ} (hnext : ∀ j < k, armHasNext G prev₀ cur₀ j)
    (hinj : ∀ a b, a ≤ k + 1 → b ≤ k + 1 →
      armVert G prev₀ cur₀ a = armVert G prev₀ cur₀ b → a = b) :
    ∀ (r : ℕ) (hr : r + 1 ≤ k + 1),
      (armWalkFrom h01 hnext 0 (r + 1) (Nat.zero_le _) hr).snd = cur₀
  | 0, _ => rfl
  | r + 1, hr => by
    dsimp only [armWalkFrom]
    simp only [Nat.reduceEqDiff, ↓reduceDIte]
    rw [walk_append_snd _ _ (fun e ↦ by
      have := hinj 0 (r + 1) (Nat.zero_le _) (by omega) e; omega)]
    exact armWalkFrom_zero_snd h01 hnext hinj r (by omega)

private theorem exists_star_iso_of_deg_ge_three {n : ℕ} (hn : 2 ≤ n) (S : FissionGraph)
    (hV : Nat.card S.V = n) (hm : S.maxMult = 1)
    (htree : S.supportSimpleGraph.IsTree) (c₀ : S.V)
    (hc₀_ge3 : 3 ≤ Nat.card (S.supportSimpleGraph.neighborSet c₀))
    (hc₀_le2 : ∀ v : S.V, v ≠ c₀ → Nat.card (S.supportSimpleGraph.neighborSet v) ≤ 2) :
    ∃ d : StarSupernovaData n, Nonempty (S.Iso (starSupernovaDataToFissionGraph d)) := by
  let _ := Fintype.ofFinite S.V
  classical
  have hcardV : Fintype.card S.V = n := by
    rw [← Nat.card_eq_fintype_card]; exact hV
  let k := Nat.card (S.supportSimpleGraph.neighborSet c₀)
  have hk3 : 3 ≤ k := hc₀_ge3
  have hk_card : Fintype.card (S.supportSimpleGraph.neighborSet c₀) = k := by
    rw [← Nat.card_eq_fintype_card]
  let eNbr : Fin k ≃ S.supportSimpleGraph.neighborSet c₀ :=
    (Fintype.equivFinOfCardEq hk_card).symm
  let u : Fin k → S.V := fun j ↦ (eNbr j).1
  have h01 : ∀ j : Fin k, S.supportSimpleGraph.Adj c₀ (u j) := fun j ↦ (eNbr j).2
  let mArm : Fin k → ℕ := fun j ↦ armEnd htree.isAcyclic (h01 j)
  let len : Fin k → ℕ+ := fun j ↦ ⟨mArm j + 1, Nat.succ_pos _⟩
  have hlen_val : ∀ j : Fin k, (len j : ℕ) = mArm j + 1 := fun _ ↦ rfl
  have hmArm_next : ∀ (j : Fin k), ∀ t < mArm j,
      armHasNext S.supportSimpleGraph c₀ (u j) t :=
    fun j _ ht ↦ armEnd_hasNext_of_lt htree.isAcyclic (h01 j) ht
  have hnext : ∀ (j : Fin k) (t : ℕ), t + 1 < (len j : ℕ) →
      armHasNext S.supportSimpleGraph c₀ (u j) t :=
    fun j t ht ↦ hmArm_next j t (by rw [hlen_val] at ht; omega)
  have hstop : ∀ j : Fin k, ¬ armHasNext S.supportSimpleGraph c₀ (u j) ((len j : ℕ) - 1) := by
    intro j
    change ¬ armHasNext S.supportSimpleGraph c₀ (u j) (armEnd htree.isAcyclic (h01 j))
    exact armEnd_not_hasNext htree.isAcyclic (h01 j)
  have hinj_arm : ∀ (j : Fin k) (a b : ℕ), a ≤ (len j : ℕ) → b ≤ (len j : ℕ) →
      armVert S.supportSimpleGraph c₀ (u j) a = armVert S.supportSimpleGraph c₀ (u j) b → a = b :=
    fun j ↦ armVert_inj htree.isAcyclic (h01 j) (hmArm_next j)
  have hadj_arm : ∀ (j : Fin k) (r : ℕ), r < (len j : ℕ) →
      S.supportSimpleGraph.Adj (armVert S.supportSimpleGraph c₀ (u j) r)
        (armVert S.supportSimpleGraph c₀ (u j) (r + 1)) :=
    fun j r hr ↦ armVert_adj_of_le (h01 j) (hmArm_next j) (by rw [hlen_val] at hr; omega)
  have hne_center : ∀ (j : Fin k) (r : ℕ), r < (len j : ℕ) →
      armVert S.supportSimpleGraph c₀ (u j) (r + 1) ≠ c₀ := by
    intro j r hr heq
    have h0 := hinj_arm j (r + 1) 0 (by omega) (Nat.zero_le _) heq
    omega
  have hdisj_arms : ∀ (j₁ j₂ : Fin k) (r₁ r₂ : ℕ),
      r₁ < (len j₁ : ℕ) → r₂ < (len j₂ : ℕ) →
      armVert S.supportSimpleGraph c₀ (u j₁) (r₁ + 1) =
        armVert S.supportSimpleGraph c₀ (u j₂) (r₂ + 1) → j₁ = j₂ ∧ r₁ = r₂ := by
    intro j₁ j₂ r₁ r₂ hr₁ hr₂ heq
    have hr₁' : r₁ + 1 ≤ mArm j₁ + 1 := by rw [hlen_val] at hr₁; omega
    have hr₂' : r₂ + 1 ≤ mArm j₂ + 1 := by rw [hlen_val] at hr₂; omega
    let p₁ := armWalkFrom (h01 j₁) (hmArm_next j₁) 0 (r₁ + 1) (Nat.zero_le _) hr₁'
    let p₂ := armWalkFrom (h01 j₂) (hmArm_next j₂) 0 (r₂ + 1) (Nat.zero_le _) hr₂'
    obtain ⟨hs₁, he₁⟩ := armWalkFrom_nodup (h01 j₁) (hmArm_next j₁)
      (armVert_inj htree.isAcyclic (h01 j₁) (hmArm_next j₁)) (Nat.zero_le _) hr₁'
    obtain ⟨hs₂, he₂⟩ := armWalkFrom_nodup (h01 j₂) (hmArm_next j₂)
      (armVert_inj htree.isAcyclic (h01 j₂) (hmArm_next j₂)) (Nat.zero_le _) hr₂'
    have hp₁ : p₁.IsPath := { support_nodup := hs₁, edges_nodup := he₁ }
    have hp₂ : p₂.IsPath := { support_nodup := hs₂, edges_nodup := he₂ }
    have hpath_eq : ∀ {v₁ v₂ : S.V} (q₁ : S.supportSimpleGraph.Walk c₀ v₁)
        (q₂ : S.supportSimpleGraph.Walk c₀ v₂) (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
        (hv : v₁ = v₂), q₁.snd = q₂.snd := by
      intro v₁ v₂ q₁ q₂ hq₁ hq₂ hv
      subst hv
      have hsub := htree.isAcyclic.subsingleton_path c₀ v₁ |>.elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact congrArg SimpleGraph.Walk.snd (congrArg Subtype.val hsub)
    have hsnd := hpath_eq p₁ p₂ hp₁ hp₂ heq
    have hsnd₁ : p₁.snd = u j₁ :=
      armWalkFrom_zero_snd (h01 j₁) (hmArm_next j₁)
        (armVert_inj htree.isAcyclic (h01 j₁) (hmArm_next j₁)) r₁ hr₁'
    have hsnd₂ : p₂.snd = u j₂ :=
      armWalkFrom_zero_snd (h01 j₂) (hmArm_next j₂)
        (armVert_inj htree.isAcyclic (h01 j₂) (hmArm_next j₂)) r₂ hr₂'
    have hsnd' : u j₁ = u j₂ := hsnd₁.symm.trans (hsnd.trans hsnd₂)
    have hj_eq : j₁ = j₂ := eNbr.injective (Subtype.ext hsnd')
    subst hj_eq
    exact ⟨rfl, by have := hinj_arm j₁ (r₁ + 1) (r₂ + 1) (by omega) (by omega) heq; omega⟩
  let g : (Unit ⊕ Σ j : Fin k, Fin (len j : ℕ)) → S.V
    | Sum.inl () => c₀
    | Sum.inr ⟨j, r⟩ => armVert S.supportSimpleGraph c₀ (u j) (r.val + 1)
  have hg_inj : Function.Injective g := by
    rintro (⟨⟩ | ⟨j₁, r₁⟩) (⟨⟩ | ⟨j₂, r₂⟩) heq
    · rfl
    · exact absurd heq.symm (hne_center j₂ r₂.val r₂.isLt)
    · exact absurd heq (hne_center j₁ r₁.val r₁.isLt)
    · obtain ⟨hj, hr⟩ := hdisj_arms j₁ j₂ r₁.val r₂.val r₁.isLt r₂.isLt heq
      subst hj
      congr 2
      exact Fin.ext hr
  have hg_surj : Function.Surjective g := by
    have hwalk : ∀ {a b : S.V} (p : S.supportSimpleGraph.Walk a b),
        (∃ x, g x = a) → ∃ y, g y = b := by
      intro a b p
      induction p with
      | nil => intro ha; exact ha
      | @cons a w b hadj p' ih =>
        rintro ⟨x, rfl⟩
        rcases x with ⟨⟩ | ⟨j, r⟩
        · let j := eNbr.symm ⟨w, hadj⟩
          have hw : u j = w := congrArg Subtype.val (eNbr.apply_symm_apply ⟨w, hadj⟩)
          exact ih ⟨Sum.inr ⟨j, ⟨0, (len j).pos⟩⟩, hw⟩
        · rcases arm_neighbor_cases (h01 j) (fun t ht ↦ hnext j t (by omega)) (hstop j)
              (fun t ht ↦ hc₀_le2 _ (hne_center j t (by omega)))
              (by omega : r.val ≤ (len j : ℕ) - 1)
              w hadj with hprev | ⟨hrm, hnext_w⟩
          · rcases hr₀ : r.val with _ | r₀
            · rw [hr₀] at hprev
              exact ih ⟨Sum.inl (), hprev.symm⟩
            · rw [hr₀] at hprev
              exact ih ⟨Sum.inr ⟨j, ⟨r₀, by omega⟩⟩, hprev.symm⟩
          · exact ih ⟨Sum.inr ⟨j, ⟨r.val + 1, by omega⟩⟩, hnext_w.symm⟩
    intro v
    obtain ⟨p⟩ := htree.connected c₀ v
    exact hwalk p ⟨Sum.inl (), rfl⟩
  let eG : (Unit ⊕ Σ j : Fin k, Fin (len j : ℕ)) ≃ S.V := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hcard_sum : 1 + ∑ j : Fin k, (len j : ℕ) = n := by
    have h1 : Fintype.card (Unit ⊕ Σ j : Fin k, Fin (len j : ℕ)) =
        1 + ∑ j : Fin k, (len j : ℕ) := by
      rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
      simp only [Fintype.card_fin]
    exact h1.symm.trans ((Fintype.card_congr eG).trans hcardV)
  let L_raw : List ℕ := List.ofFn fun j : Fin k ↦ (len j : ℕ)
  let M : Multiset ℕ := ↑L_raw
  have hM_sum : M.sum = n - 1 := by
    change L_raw.sum = n - 1
    dsimp only [L_raw]
    rw [List.sum_ofFn]
    omega
  let P : (n - 1).Partition := Nat.Partition.ofSums (n - 1) M hM_sum
  have hP_parts : P.parts = M := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    rw [Multiset.mem_coe, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (len j).ne_zero
  have hP_card : 3 ≤ P.parts.card := by
    rw [hP_parts]
    change 3 ≤ L_raw.length
    dsimp only [L_raw]
    rw [List.length_ofFn]
    exact hk3
  let d : StarSupernovaData n := some ⟨P, hP_card⟩
  let L : List ℕ+ := partitionPosList P
  have hs_perm : (P.parts.sort (· ≤ ·)).Perm L_raw := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hP_parts]
  obtain ⟨eFin, heFin⟩ := list_perm_equiv_fin hs_perm
  have hL_len : L.length = k := by
    dsimp only [L]
    rw [length_partitionPosList]
    have : P.parts.card = L_raw.length := by rw [hP_parts]; rfl
    rw [this]
    dsimp only [L_raw]
    rw [List.length_ofFn]
  have hsort_len : (P.parts.sort (· ≤ ·)).length = L.length := by
    dsimp only [L]
    rw [Multiset.length_sort, length_partitionPosList]
  let σ : Fin L.length ≃ Fin k :=
    (finCongr hsort_len.symm).trans
      (eFin.trans (finCongr (by dsimp only [L_raw]; rw [List.length_ofFn])))
  have hlen_σ : ∀ i : Fin L.length, (L[i] : ℕ) = (len (σ i) : ℕ) := by
    intro i
    have hlt : i.val < (P.parts.sort (· ≤ ·)).length := by rw [hsort_len]; exact i.isLt
    have h1 : (L[i] : ℕ) = (P.parts.sort (· ≤ ·))[i.val]'hlt := by
      have hm_eq : L.map PNat.val = P.parts.sort (· ≤ ·) :=
        map_val_posListOfSorted' (P.parts.sort (· ≤ ·))
          (fun x hx ↦ P.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx))
      have hget := congrArg (fun l : List ℕ ↦ l[i.val]?) hm_eq
      rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    let i' : Fin (P.parts.sort (· ≤ ·)).length := ⟨i.val, hlt⟩
    have h2 : (P.parts.sort (· ≤ ·))[i.val]'hlt = L_raw[(eFin i').val] := heFin i'
    rw [h1, h2]
    dsimp only [L_raw, σ, i']
    rw [List.getElem_ofFn]
    rfl
  let eStar : (Unit ⊕ Σ j : Fin k, Fin (len j : ℕ)) ≃
      (Unit ⊕ Σ i : Fin L.length, Fin (L[i] : ℕ)) :=
    Equiv.sumCongr (Equiv.refl Unit)
      { toFun := fun ⟨j, r⟩ ↦
          ⟨σ.symm j, ⟨r.val, by rw [hlen_σ, Equiv.apply_symm_apply]; exact r.isLt⟩⟩
        invFun := fun ⟨i, r⟩ ↦ ⟨σ i, ⟨r.val, by rw [← hlen_σ]; exact r.isLt⟩⟩
        left_inv := fun ⟨j, r⟩ ↦ by
          refine Sigma.ext (Equiv.apply_symm_apply σ j) ?_
          dsimp only
          rw [Fin.heq_ext_iff
            (congrArg (fun x ↦ (len x : ℕ)) (Equiv.apply_symm_apply σ j))]
        right_inv := fun ⟨i, r⟩ ↦ by
          refine Sigma.ext (Equiv.symm_apply_apply σ i) ?_
          dsimp only
          rw [Fin.heq_ext_iff
            (congrArg (fun x : Fin L.length ↦ (L[x] : ℕ)) (Equiv.symm_apply_apply σ i))] }
  refine ⟨d, ⟨fissionGraphIso_of_maxMult_eq_one (by omega)
    (by rw [maxMult_starSupernovaDataToFissionGraph hn]) (eG.symm.trans eStar) ?_⟩⟩
  intro x y
  obtain ⟨ax, rfl⟩ := eG.surjective x
  obtain ⟨ay, rfl⟩ := eG.surjective y
  change S.supportSimpleGraph.Adj (g ax) (g ay) ↔
    0 < starMultOfLengths L ((eG.symm.trans eStar) (eG ax)) ((eG.symm.trans eStar) (eG ay))
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases ax with ⟨⟩ | ⟨j₁, r₁⟩ <;> rcases ay with ⟨⟩ | ⟨j₂, r₂⟩
  · dsimp only [g, eStar]
    simp only [S.supportSimpleGraph.irrefl, Equiv.sumCongr_apply, Sum.map_inl,
      starMultOfLengths_def, Sum.elim_inl, Nat.lt_irrefl]
  · dsimp only [g, eStar]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
      starMultOfLengths_def, Sum.elim_inl, Sum.elim_inr]
    split_ifs with hr0
    · simp only [hr0, zero_add, Nat.zero_lt_one, iff_true]
      exact h01 j₂
    · simp only [Nat.lt_irrefl, iff_false]
      intro hadj
      rcases hr_s : r₂.val with _ | r₀
      · exact hr0 hr_s
      · rw [hr_s] at hadj
        let j' := eNbr.symm ⟨_, hadj⟩
        have hj' : u j' = armVert S.supportSimpleGraph c₀ (u j₂) (r₀ + 1 + 1) :=
          congrArg Subtype.val (eNbr.apply_symm_apply ⟨_, hadj⟩)
        have := (hdisj_arms j' j₂ 0 (r₀ + 1) (len j').pos (by omega) hj').2
        omega
  · dsimp only [g, eStar]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
      starMultOfLengths_def, Sum.elim_inl, Sum.elim_inr]
    split_ifs with hr0
    · simp only [hr0, zero_add, Nat.zero_lt_one, iff_true]
      exact (h01 j₁).symm
    · simp only [Nat.lt_irrefl, iff_false]
      intro hadj
      rcases hr_s : r₁.val with _ | r₀
      · exact hr0 hr_s
      · rw [hr_s] at hadj
        let j' := eNbr.symm ⟨_, hadj.symm⟩
        have hj' : u j' = armVert S.supportSimpleGraph c₀ (u j₁) (r₀ + 1 + 1) :=
          congrArg Subtype.val (eNbr.apply_symm_apply ⟨_, hadj.symm⟩)
        have := (hdisj_arms j' j₁ 0 (r₀ + 1) (len j').pos (by omega) hj').2
        omega
  · dsimp only [g, eStar]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk, starMultOfLengths_def,
      Sum.elim_inr, σ.symm.injective.eq_iff]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, hstep⟩
      simp only [Nat.zero_lt_one, iff_true]
      rcases hstep with hup | hdn
      · rw [← hup]; exact hadj_arm j₁ (r₁.val + 1) (by omega)
      · rw [← hdn]; exact (hadj_arm j₁ (r₂.val + 1) (by omega)).symm
    · simp only [Nat.lt_irrefl, iff_false]
      intro hadj
      rcases arm_neighbor_cases (h01 j₁) (fun t ht ↦ hnext j₁ t (by omega)) (hstop j₁)
          (fun t ht ↦ hc₀_le2 _ (hne_center j₁ t (by omega))) (by omega : r₁.val ≤ (len j₁ : ℕ) - 1)
          _ hadj with hprev | ⟨hrm, hnext_2⟩
      · rcases hr₁_s : r₁.val with _ | r₀
        · rw [hr₁_s] at hprev
          exact hne_center j₂ r₂.val r₂.isLt hprev
        · rw [hr₁_s] at hprev
          obtain ⟨rfl, hr_eq⟩ := hdisj_arms j₂ j₁ r₂.val r₀ r₂.isLt (by omega) hprev
          exact hcond ⟨rfl, Or.inr (by omega)⟩
      · obtain ⟨rfl, hr_eq⟩ := hdisj_arms j₂ j₁ r₂.val (r₁.val + 1) r₂.isLt (by omega) hnext_2
        exact hcond ⟨rfl, Or.inl (by omega)⟩

private theorem exists_starSupernovaData_iso {n : ℕ} (hn : 2 ≤ n) (S : FissionGraph)
    (hV : Nat.card S.V = n) (hm : S.maxMult = 1)
    (hstar : IsStarShapedTree S.supportSimpleGraph) :
    ∃ d : StarSupernovaData n, Nonempty (S.Iso (starSupernovaDataToFissionGraph d)) := by
  obtain ⟨c₀, hc₀⟩ := hstar.2
  by_cases hc₀_deg : Nat.card (S.supportSimpleGraph.neighborSet c₀) ≤ 2
  · refine ⟨none, exists_path_iso_of_deg_le_two hn S hV hm hstar.1 ?_⟩
    intro v
    by_cases hv : v = c₀
    · subst hv; exact hc₀_deg
    · exact hc₀ v hv
  · exact exists_star_iso_of_deg_ge_three hn S hV hm hstar.1 c₀ (by omega) hc₀

/-- **Lemma 9 (`counting.tex:1244–1257`)**: for every $n \ge 2$, the number $N_2(n)$ of
isomorphism classes of star-shaped simply-laced supernova graphs with $n$ nodes satisfies
$$N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor.$$ -/
theorem lemma9_N2_star_shaped_count {n : ℕ} (hn : 2 ≤ n) :
    N2 n = Fintype.card (n - 1).Partition - (n - 1) / 2 := by
  rw [N2_def, ← card_starSupernovaData hn]
  refine Nat.card_congr
    { toFun := fun c ↦
        (exists_starSupernovaData_iso hn c.2.2.2.choose
          (by rw [← FissionGraphClass.numVertices_of, c.2.2.2.choose_spec.1]; exact c.2.1)
          (by rw [← FissionGraphClass.maxMult_of, c.2.2.2.choose_spec.1]; exact c.2.2.1)
          c.2.2.2.choose_spec.2.2).choose
      invFun := fun d ↦
        ⟨FissionGraphClass.of (starSupernovaDataToFissionGraph d),
          by rw [FissionGraphClass.numVertices_of]
             exact card_starSupernovaDataToFissionGraph_V hn d,
          by rw [FissionGraphClass.maxMult_of]
             exact maxMult_starSupernovaDataToFissionGraph hn d,
          starSupernovaDataToFissionGraph d, rfl,
          isSupernovaGraph_starSupernovaDataToFissionGraph hn d,
          isStarShapedTree_starSupernovaDataToFissionGraph hn d⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        dsimp only
        have hp := c.2.2.2
        set d := (exists_starSupernovaData_iso hn hp.choose
          (by rw [← FissionGraphClass.numVertices_of, hp.choose_spec.1]; exact c.2.1)
          (by rw [← FissionGraphClass.maxMult_of, hp.choose_spec.1]; exact c.2.2.1)
          hp.choose_spec.2.2).choose
        obtain ⟨e⟩ := (exists_starSupernovaData_iso hn hp.choose
          (by rw [← FissionGraphClass.numVertices_of, hp.choose_spec.1]; exact c.2.1)
          (by rw [← FissionGraphClass.maxMult_of, hp.choose_spec.1]; exact c.2.2.1)
          hp.choose_spec.2.2).choose_spec
        exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hp.choose_spec.1
      right_inv := fun d ↦ by
        dsimp only
        have hp : ∃ S : FissionGraph,
            FissionGraphClass.of S = FissionGraphClass.of (starSupernovaDataToFissionGraph d) ∧
            IsSupernovaGraph S ∧ IsStarShapedTree S.supportSimpleGraph :=
          ⟨starSupernovaDataToFissionGraph d, rfl,
            isSupernovaGraph_starSupernovaDataToFissionGraph hn d,
            isStarShapedTree_starSupernovaDataToFissionGraph hn d⟩
        set d' := (exists_starSupernovaData_iso hn hp.choose
          (by rw [← FissionGraphClass.numVertices_of, hp.choose_spec.1,
                FissionGraphClass.numVertices_of]
              exact card_starSupernovaDataToFissionGraph_V hn d)
          (by rw [← FissionGraphClass.maxMult_of, hp.choose_spec.1,
                FissionGraphClass.maxMult_of]
              exact maxMult_starSupernovaDataToFissionGraph hn d)
          hp.choose_spec.2.2).choose
        obtain ⟨e₁⟩ := (exists_starSupernovaData_iso hn hp.choose
          (by rw [← FissionGraphClass.numVertices_of, hp.choose_spec.1,
                FissionGraphClass.numVertices_of]
              exact card_starSupernovaDataToFissionGraph_V hn d)
          (by rw [← FissionGraphClass.maxMult_of, hp.choose_spec.1,
                FissionGraphClass.maxMult_of]
              exact maxMult_starSupernovaDataToFissionGraph hn d)
          hp.choose_spec.2.2).choose_spec
        obtain ⟨e₂⟩ := FissionGraphClass.of_eq_iff.mp hp.choose_spec.1
        exact starSupernovaDataToFissionGraph_iso_imp_eq (e₁.symm.trans e₂) }

private theorem isSupernovaGraph_of_iso {S₁ S₂ : FissionGraph} (e : S₁.Iso S₂)
    (h : IsSupernovaGraph S₂) : IsSupernovaGraph S₁ :=
  let ⟨G, legLen, hreal, ⟨e₂⟩⟩ := h
  ⟨G, legLen, hreal, ⟨e.trans e₂⟩⟩

/-- Every finite multigraph `S` on at least `2` vertices with maximum edge multiplicity `≤ 1`
whose support graph is a star-shaped tree automatically has `S.maxMult = 1` and arises as a
supernova graph (`counting.tex:1244–1257`). -/
theorem isSupernovaGraph_of_isStarShapedTree (S : FissionGraph)
    (hn : 2 ≤ Nat.card S.V) (hm : S.maxMult ≤ 1)
    (hstar : IsStarShapedTree S.supportSimpleGraph) :
    S.maxMult = 1 ∧ IsSupernovaGraph S := by
  let _ := Fintype.ofFinite S.V
  have hcard : 1 < Fintype.card S.V := by rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hcard
  obtain ⟨wlk⟩ := hstar.1.connected u v
  have hex_edge : ∃ a b : S.V, 0 < S.mult a b := by
    rcases wlk with _ | @⟨_, b, _, hadj, _⟩
    · exact absurd rfl huv
    · exact ⟨u, b, hadj⟩
  obtain ⟨a, b, hab⟩ := hex_edge
  have hm1 : S.maxMult = 1 := le_antisymm hm (le_trans hab (S.mult_le_maxMult a b))
  obtain ⟨d, ⟨e⟩⟩ := exists_starSupernovaData_iso hn S rfl hm1 hstar
  exact ⟨hm1, isSupernovaGraph_of_iso e (isSupernovaGraph_starSupernovaDataToFissionGraph hn d)⟩

/-- **Lemma 9 (`counting.tex:1247–1249`, general star-shaped tree formulation)**: for every
$n \ge 1$, the number of isomorphism classes of simply-laced graphs (`maxMult ≤ 1`) with $n$
nodes whose support graph is a star-shaped tree equals $p(n - 1) - \lfloor (n - 1)/2 \rfloor$. -/
theorem card_starShapedTree_fissionGraphClass {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult ≤ 1 ∧
      ∃ S : FissionGraph, FissionGraphClass.of S = c ∧
        IsStarShapedTree S.supportSimpleGraph} =
      Fintype.card (n - 1).Partition - (n - 1) / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hcard0 : Fintype.card (0 : ℕ).Partition = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 0, fun P ↦
        Nat.Partition.ext (by
          have hp0 : P.parts = 0 := by
            refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
            have hp := P.parts_pos hx
            have hs := Multiset.le_sum_of_mem hx
            rw [P.parts_sum] at hs
            omega
          have hi0 : (Nat.Partition.indiscrete 0).parts = 0 := by
            simp
          exact hp0.trans hi0.symm)⟩
    rw [Nat.sub_self, hcard0]
    change _ = 1
    rw [Nat.card_eq_one_iff_exists]
    let z0 : (pathFissionGraph 1).V := (0 : Fin 1)
    have hsub1 : Subsingleton (pathFissionGraph 1).V := inferInstanceAs (Subsingleton (Fin 1))
    have hne1 : Nonempty (pathFissionGraph 1).V := ⟨z0⟩
    refine ⟨⟨FissionGraphClass.of (pathFissionGraph 1),
      by rw [FissionGraphClass.numVertices_of]; exact Nat.card_unique,
      by rw [FissionGraphClass.maxMult_of, FissionGraph.maxMult_le_iff]
         intro i j
         rw [hsub1.elim i j, (pathFissionGraph 1).loopless]
         exact Nat.zero_le _,
      pathFissionGraph 1, rfl,
      ⟨⟨⟨fun u v ↦ hsub1.elim u v ▸ SimpleGraph.Reachable.refl u⟩, fun u w hw ↦ by
        rcases w with _ | @⟨_, b, _, hadj, _⟩
        · exact hw.ne_nil rfl
        · rw [hsub1.elim u b] at hadj
          exact (pathFissionGraph 1).supportSimpleGraph.irrefl hadj⟩, z0,
        fun v hv ↦ absurd (hsub1.elim v z0) hv⟩⟩, ?_⟩
    rintro ⟨c, hcV, _, S, rfl, _⟩
    apply Subtype.ext
    rw [FissionGraphClass.numVertices_of] at hcV
    have hsub : Subsingleton S.V := (Nat.card_eq_one_iff_unique.mp hcV).1
    have hne : Nonempty S.V := (Nat.card_eq_one_iff_unique.mp hcV).2
    exact FissionGraphClass.of_eq_iff.mpr
      ⟨{ equiv :=
           { toFun := fun _ ↦ z0
             invFun := fun _ ↦ hne.some
             left_inv := fun _ ↦ hsub.elim _ _
             right_inv := fun _ ↦ hsub1.elim _ _ }
         mult_comm := fun u v ↦ by
           change (pathFissionGraph 1).mult z0 z0 = S.mult u v
           rw [(pathFissionGraph 1).loopless z0, hsub.elim u v, S.loopless] }⟩
  · rw [← lemma9_N2_star_shaped_count hn2, N2_def]
    refine Nat.card_congr
      { toFun := fun c ↦
          let S := c.2.2.2.choose
          have hS := c.2.2.2.choose_spec.1
          have hstar := c.2.2.2.choose_spec.2
          have hV : Nat.card S.V = n := by
            rw [← FissionGraphClass.numVertices_of, hS]; exact c.2.1
          have hm : S.maxMult ≤ 1 := by
            rw [← FissionGraphClass.maxMult_of, hS]; exact c.2.2.1
          have hsup := isSupernovaGraph_of_isStarShapedTree S (by omega) hm hstar
          ⟨c.1, c.2.1, by rw [← hS, FissionGraphClass.maxMult_of]; exact hsup.1,
            S, hS, hsup.2, hstar⟩
        invFun := fun c ↦
          ⟨c.1, c.2.1, c.2.2.1.le, c.2.2.2.choose, c.2.2.2.choose_spec.1,
            c.2.2.2.choose_spec.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- The 3-node affine $\widehat{A}_2$ triangle supernova graph (`K_3` core with zero attached legs;
Figure 10 / `counting.tex:1365–1366`). -/
noncomputable def triangleSupernovaGraph : FissionGraph :=
  fissionGraphOfTree (slopeTwoTree (id : Fin 3 → Fin 3) Function.surjective_id)

private theorem triangleSupernovaGraph_mult_of_ne {u v : Fin 3} (huv : u ≠ v) :
    triangleSupernovaGraph.mult u v = 1 := by
  let T₃ := slopeTwoTree (id : Fin 3 → Fin 3) Function.surjective_id
  have hs₃ : T₃.slope = 2 :=
    slope_slopeTwoTree (id : Fin 3 → Fin 3) Function.surjective_id (by simp)
  have hne : (u : T₃.J 1) ≠ (v : T₃.J 1) := huv
  change treeEdgeMult T₃ u v = 1
  rw [treeEdgeMult_of_ne T₃ hne]
  have hbh : branchHeight T₃ u v = 3 := by
    apply le_antisymm
    · have hle := branchHeight_le_slope_succ T₃ u v; omega
    · by_contra hlt
      have hle2 : branchHeight T₃ u v ≤ 2 := by omega
      have hanc := (branchHeight_le_iff T₃ u v 2 (by omega)).mp hle2
      have hanc' : T₃.π 1 u = T₃.π 1 v := hanc
      have hheq : HEq u v :=
        (heq_slopeTwoPi_one (id : Fin 3 → Fin 3) u).symm.trans
          ((heq_of_eq hanc').trans (heq_slopeTwoPi_one (id : Fin 3 → Fin 3) v))
      exact huv (eq_of_heq hheq)
  omega

/-- **Acyclicity witness for `counting.tex:1245`**: both `triangleSupernovaGraph` ($\widehat{A}_2$)
and `pathFissionGraph 3` ($A_3$) are $3$-node simply-laced supernova graphs with connected support
and all vertex degrees $\le 2$ (hence zero vertices of degree $> 2$), yet they represent distinct
isomorphism classes (`¬ IsTree` vs `IsTree`), whereas $N_2(3) = 1$. -/
theorem three_node_connected_deg_le_two_counterexample :
    (Nat.card triangleSupernovaGraph.V = 3 ∧
      triangleSupernovaGraph.maxMult = 1 ∧
      IsSupernovaGraph triangleSupernovaGraph ∧
      triangleSupernovaGraph.IsConnected ∧
      (∀ v : triangleSupernovaGraph.V,
        Nat.card (triangleSupernovaGraph.supportSimpleGraph.neighborSet v) ≤ 2) ∧
      ¬ triangleSupernovaGraph.supportSimpleGraph.IsTree) ∧
    (Nat.card (pathFissionGraph 3).V = 3 ∧
      (pathFissionGraph 3).maxMult = 1 ∧
      IsSupernovaGraph (pathFissionGraph 3) ∧
      (pathFissionGraph 3).IsConnected ∧
      (∀ v : (pathFissionGraph 3).V,
        Nat.card ((pathFissionGraph 3).supportSimpleGraph.neighborSet v) ≤ 2) ∧
      (pathFissionGraph 3).supportSimpleGraph.IsTree) ∧
    FissionGraphClass.of triangleSupernovaGraph ≠ FissionGraphClass.of (pathFissionGraph 3) ∧
    N2 3 = 1 := by
  let T₃ := slopeTwoTree (id : Fin 3 → Fin 3) Function.surjective_id
  have hs₃ : T₃.slope = 2 :=
    slope_slopeTwoTree (id : Fin 3 → Fin 3) Function.surjective_id (by simp)
  have hV_tri : Nat.card triangleSupernovaGraph.V = 3 := by
    change Nat.card (Fin 3) = 3; simp
  have hm_tri : triangleSupernovaGraph.maxMult = 1 := by
    have h := maxMult_fissionGraphOfTree_eq (T := T₃) (by omega)
    change triangleSupernovaGraph.maxMult = T₃.slope - 1 at h
    omega
  have hsup_tri : IsSupernovaGraph triangleSupernovaGraph :=
    ⟨triangleSupernovaGraph, fun _ ↦ 0, ⟨T₃, by omega, ⟨FissionGraph.Iso.refl _⟩⟩,
      ⟨{ equiv :=
           { toFun := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
             invFun := fun p ↦ p.1
             left_inv := fun _ ↦ rfl
             right_inv := fun ⟨v, ⟨r, hr⟩⟩ ↦ by
               have hr0 : r = 0 := by change r < 1 at hr; omega
               subst hr0
               rfl }
         mult_comm := fun u v ↦ by
           classical
           change supernovaMult triangleSupernovaGraph (fun _ ↦ 0) ⟨u, _⟩ ⟨v, _⟩ =
             triangleSupernovaGraph.mult u v
           rw [supernovaMult_def]
           by_cases huv : u = v
           · subst huv; simp [triangleSupernovaGraph.loopless]
           · simp [huv] }⟩⟩
  have hconn_tri : triangleSupernovaGraph.IsConnected := by
    let v0 : triangleSupernovaGraph.V := (0 : Fin 3)
    have _ : Nonempty triangleSupernovaGraph.V := ⟨v0⟩
    refine ⟨⟨v0⟩, SimpleGraph.Connected.mk fun (u v : Fin 3) ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      change 0 < triangleSupernovaGraph.mult u v
      rw [triangleSupernovaGraph_mult_of_ne huv]
      exact Nat.zero_lt_one
  have hdeg_tri : ∀ v : triangleSupernovaGraph.V,
      Nat.card (triangleSupernovaGraph.supportSimpleGraph.neighborSet v) ≤ 2 := by
    intro (v : Fin 3)
    refine card_neighborSet_le_two_of_mem_pair
      (a := (⟨(v.val + 1) % 3, by omega⟩ : Fin 3))
      (b := (⟨(v.val + 2) % 3, by omega⟩ : Fin 3)) ?_
    intro (w : Fin 3) hw
    have hne : w.val ≠ v.val := fun e ↦
      triangleSupernovaGraph.supportSimpleGraph.irrefl (Fin.ext e ▸ hw)
    have hmod : w.val = (v.val + 1) % 3 ∨ w.val = (v.val + 2) % 3 := by omega
    exact hmod.imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h)
  have hno_iso : ¬ Nonempty (triangleSupernovaGraph.Iso (pathFissionGraph 3)) := by
    rintro ⟨e⟩
    let p0 : (pathFissionGraph 3).V := (0 : Fin 3)
    let p2 : (pathFissionGraph 3).V := (2 : Fin 3)
    let uw : triangleSupernovaGraph.V := e.equiv.symm p0
    let vw : triangleSupernovaGraph.V := e.equiv.symm p2
    let u : Fin 3 := uw
    let v : Fin 3 := vw
    have huv : u ≠ v := fun h ↦ by
      have h' : p0 = p2 := by
        have := congrArg e.equiv h
        exact (e.equiv.apply_symm_apply p0).symm.trans (this.trans (e.equiv.apply_symm_apply p2))
      have hval : (p0 : Fin 3).val = (p2 : Fin 3).val := congrArg Fin.val h'
      exact absurd hval (by decide)
    have h1 : triangleSupernovaGraph.mult uw vw = 1 := triangleSupernovaGraph_mult_of_ne huv
    have h2 := e.mult_comm uw vw
    rw [e.equiv.apply_symm_apply p0, e.equiv.apply_symm_apply p2, h1] at h2
    have h0 : (pathFissionGraph 3).mult p0 p2 = 0 := by decide
    omega
  have hnot_tree : ¬ triangleSupernovaGraph.supportSimpleGraph.IsTree := fun htree ↦
    hno_iso (exists_path_iso_of_deg_le_two (by omega) _ hV_tri hm_tri htree hdeg_tri)
  have hV_path : Nat.card (pathFissionGraph 3).V = 3 :=
    card_starSupernovaDataToFissionGraph_V (by omega) none
  have hm_path : (pathFissionGraph 3).maxMult = 1 :=
    maxMult_starSupernovaDataToFissionGraph (by omega) none
  have hsup_path : IsSupernovaGraph (pathFissionGraph 3) :=
    isSupernovaGraph_starSupernovaDataToFissionGraph (by omega) none
  have hstar_path : IsStarShapedTree (pathFissionGraph 3).supportSimpleGraph :=
    isStarShapedTree_starSupernovaDataToFissionGraph (by omega) none
  have hdeg_path : ∀ v : (pathFissionGraph 3).V,
      Nat.card ((pathFissionGraph 3).supportSimpleGraph.neighborSet v) ≤ 2 := by
    intro (v : Fin 3)
    refine card_neighborSet_le_two_of_mem_pair
      (a := (⟨v.val - 1, by omega⟩ : Fin 3))
      (b := (⟨min 2 (v.val + 1), by omega⟩ : Fin 3)) ?_
    intro (w : Fin 3) hw
    change 0 < (if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0) at hw
    split_ifs at hw with h
    · rcases h with h1 | h2
      · exact Or.inr (Fin.ext (by dsimp only; omega))
      · exact Or.inl (Fin.ext (by dsimp only; omega))
    · omega
  have hN2_3 : N2 3 = 1 := by
    rw [lemma9_N2_star_shaped_count (by omega), ← Phi_two_eq_partition (by omega), Phi_eq_PhiTable]
    decide
  exact ⟨⟨hV_tri, hm_tri, hsup_tri, hconn_tri, hdeg_tri, hnot_tree⟩,
    ⟨hV_path, hm_path, hsup_path, ⟨⟨(0 : Fin 3)⟩, hstar_path.1.connected⟩,
      hdeg_path, hstar_path.1⟩,
    fun heq ↦ hno_iso (FissionGraphClass.of_eq_iff.mp heq),
    hN2_3⟩

/-! ### Intrinsic core characterization and non-star core uniqueness (`counting.tex:1260–1286`) -/

/-- A vertex of a `FissionGraph` is *cyclic* if it lies on at least one cycle of the underlying
simple graph (`counting.tex:1264–1276`). -/
def FissionGraph.IsCyclicVertex (S : FissionGraph) (v : S.V) : Prop :=
  ∃ (u : S.V) (w : S.supportSimpleGraph.Walk u u), w.IsCycle ∧ v ∈ w.support

/-- Graph isomorphism preserves `IsCyclicVertex`. -/
theorem isCyclicVertex_iff_of_iso {S₁ S₂ : FissionGraph} (e : S₁.Iso S₂) (v : S₁.V) :
    S₁.IsCyclicVertex v ↔ S₂.IsCyclicVertex (e.equiv v) := by
  let giso : S₁.supportSimpleGraph ≃g S₂.supportSimpleGraph :=
    { toEquiv := e.equiv
      map_rel_iff' := by
        intro a b
        change 0 < S₂.mult (e.equiv a) (e.equiv b) ↔ 0 < S₁.mult a b
        rw [e.mult_comm] }
  constructor
  · rintro ⟨u, w, hw, hmem⟩
    exact ⟨giso.toHom u, w.map giso.toHom, hw.map giso.injective,
      by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hmem⟩
  · rintro ⟨u, w, hw, hmem⟩
    refine ⟨giso.symm.toHom u, w.map giso.symm.toHom, hw.map giso.symm.injective, ?_⟩
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨e.equiv v, hmem, e.equiv.symm_apply_apply v⟩

/-- No leg vertex (`m ≥ 1`) in `supernovaGraphOfCore` can lie on a cycle. -/
theorem not_isCyclicVertex_supernova_leg {G : FissionGraph} (legLen : G.V → ℕ)
    (v : G.V) (m : Fin (legLen v + 1)) (hm : 1 ≤ m.val) :
    ¬ (supernovaGraphOfCore G legLen).IsCyclicVertex ⟨v, m⟩ := by
  classical
  rintro ⟨u, w, hw, hmem⟩
  let S := supernovaGraphOfCore G legLen
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_mem_of_ne_nil
    (l := w.support.map (fun z : S.V ↦ z.2.val))
    (by simp [SimpleGraph.Walk.support_ne_nil])
  rw [List.mem_map] at hM_mem
  obtain ⟨z₀, hz₀_mem, rfl⟩ := hM_mem
  have hm_le_M : m.val ≤ z₀.2.val := hM_max m.val (List.mem_map_of_mem hmem)
  obtain ⟨a, b, ha_mem, hb_mem, hab, hza, hzb⟩ := walk_isCycle_exists_two_adj hw hz₀_mem
  have ha_le : a.2.val ≤ z₀.2.val := hM_max a.2.val (List.mem_map_of_mem ha_mem)
  have hb_le : b.2.val ≤ z₀.2.val := hM_max b.2.val (List.mem_map_of_mem hb_mem)
  have huniq_nbr : ∀ (y : S.V), S.supportSimpleGraph.Adj z₀ y → y.2.val ≤ z₀.2.val →
      y = ⟨z₀.1, ⟨z₀.2.val - 1, by omega⟩⟩ := by
    intro y hadj hy_le
    have hm_pos : 0 < supernovaMult G legLen z₀ y := hadj
    rw [supernovaMult_def] at hm_pos
    by_cases h1 : z₀.1 = y.1
    · simp only [h1, ↓reduceIte] at hm_pos
      rcases y with ⟨yv, ym⟩
      dsimp only at h1 hy_le hm_pos
      subst h1
      have hstep : z₀.2.val + 1 = ym.val ∨ ym.val + 1 = z₀.2.val := by
        split_ifs at hm_pos with hs
        · exact hs
        · omega
      exact congrArg (Sigma.mk z₀.1) (Fin.ext (by dsimp only; omega))
    · simp only [h1, ↓reduceIte] at hm_pos
      split_ifs at hm_pos <;> omega
  exact hab ((huniq_nbr a hza ha_le).trans (huniq_nbr b hzb hb_le).symm)

private theorem isCyclicVertex_of_realized_nonStar {G : FissionGraph}
    (hreal : IsRealizedFissionGraph G) (hm : G.maxMult = 1)
    (hnonstar : ¬ IsStarShapedTree G.supportSimpleGraph) (v : G.V) :
    G.IsCyclicVertex v := by
  obtain ⟨T, hsT, ⟨eT⟩⟩ := hreal
  rw [isCyclicVertex_iff_of_iso eT v]
  let x₀ : (fissionGraphOfTree T).V := eT.equiv v
  have hnonstarT : ¬ IsStarShapedTree (fissionGraphOfTree T).supportSimpleGraph := by
    intro hstarT
    let giso : (fissionGraphOfTree T).supportSimpleGraph ≃g G.supportSimpleGraph :=
      { toEquiv := eT.equiv.symm
        map_rel_iff' := by
          intro a b
          change 0 < G.mult (eT.equiv.symm a) (eT.equiv.symm b) ↔
            0 < (fissionGraphOfTree T).mult a b
          have hmc := eT.mult_comm (eT.equiv.symm a) (eT.equiv.symm b)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hmc
          rw [hmc] }
    obtain ⟨c, hc⟩ := hstarT.2
    refine hnonstar ⟨giso.isTree_iff.mp hstarT.1, eT.equiv.symm c, ?_⟩
    intro w hwc
    have hcard_eq : Nat.card (G.supportSimpleGraph.neighborSet w) =
        Nat.card ((fissionGraphOfTree T).supportSimpleGraph.neighborSet (eT.equiv w)) :=
      Nat.card_congr
        { toFun := fun z ↦ ⟨giso.symm z.1, giso.symm.map_rel_iff.mpr z.2⟩
          invFun := fun z ↦ ⟨giso z.1, by
            have hz := giso.map_rel_iff.mpr z.2
            dsimp only [giso, RelIso.coe_fn_mk, Equiv.coe_fn_mk] at hz
            rwa [Equiv.symm_apply_apply] at hz⟩
          left_inv := fun z ↦ Subtype.ext (giso.apply_symm_apply z.1)
          right_inv := fun z ↦ Subtype.ext (giso.symm_apply_apply z.1) }
    rw [hcard_eq]
    exact hc _ fun e ↦ hwc (eT.equiv.injective (e.trans (eT.equiv.apply_symm_apply c).symm))
  have hmT : (fissionGraphOfTree T).maxMult = 1 :=
    (eT.symm.maxMult_eq).trans hm
  have hs : T.slope = 2 := by
    have hm_eq := maxMult_fissionGraphOfTree_eq hsT
    omega
  have hcond := mt (isStarShapedTree_support_fissionGraphOfTree_iff hs).mpr hnonstarT
  have hadj_diff : ∀ a b : (fissionGraphOfTree T).V, T.π 1 a ≠ T.π 1 b →
      (fissionGraphOfTree T).supportSimpleGraph.Adj a b := by
    intro a b hne
    have hij : a ≠ b := fun e ↦ hne (congrArg (T.π 1) e)
    change 0 < treeEdgeMult T a b
    rw [treeEdgeMult_of_ne T hij]
    have hnot2 : ¬ branchHeight T a b ≤ 2 := by
      rw [branchHeight_le_iff T a b 2 (by omega)]
      exact hne
    omega
  let y₀ : T.J 2 := T.π 1 x₀
  classical
  let _ := T.finiteJ 1
  let _ := T.finiteJ 2
  let _ := Fintype.ofFinite (T.J 1)
  let _ := Fintype.ofFinite (T.J 2)
  have hcu : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_unit]
  by_cases hc2 : Nat.card (T.J 2) = 2
  · have hfib_ge2 : ∀ y : T.J 2, 2 ≤ Nat.card {i : T.J 1 // T.π 1 i = y} := by
      by_contra hnot
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      have hpos : 0 < Nat.card {i : T.J 1 // T.π 1 i = y} := by
        obtain ⟨x, hx⟩ := T.surjective_π 1 y
        have : Nonempty {i : T.J 1 // T.π 1 i = y} := ⟨⟨x, hx⟩⟩
        exact Nat.card_pos
      exact hcond ⟨hc2, y, by omega⟩
    have hy₀_ge2 := hfib_ge2 y₀
    have hex_x₁ : ∃ x₁ : (fissionGraphOfTree T).V, T.π 1 x₁ = y₀ ∧ x₁ ≠ x₀ := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective (fun _ : {i : T.J 1 // T.π 1 i = y₀} ↦ ()) :=
        fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ Subtype.ext ((hall a ha).trans (hall b hb).symm)
      have hle := Nat.card_le_card_of_injective _ hinj
      rw [hcu] at hle
      omega
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hex_x₁
    have hex_y₁ : ∃ y₁ : T.J 2, y₁ ≠ y₀ := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective (fun _ : T.J 2 ↦ ()) :=
        fun a b _ ↦ (hall a).trans (hall b).symm
      have hle := Nat.card_le_card_of_injective _ hinj
      rw [hcu] at hle
      omega
    obtain ⟨y₁, hy₁_ne⟩ := hex_y₁
    have hy₁_ge2 := hfib_ge2 y₁
    obtain ⟨w₀, hw₀⟩ := T.surjective_π 1 y₁
    let w₀' : (fissionGraphOfTree T).V := w₀
    have hex_w₁ : ∃ w₁ : (fissionGraphOfTree T).V, T.π 1 w₁ = y₁ ∧ w₁ ≠ w₀' := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective (fun _ : {i : T.J 1 // T.π 1 i = y₁} ↦ ()) :=
        fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ Subtype.ext ((hall a ha).trans (hall b hb).symm)
      have hle := Nat.card_le_card_of_injective _ hinj
      rw [hcu] at hle
      omega
    obtain ⟨w₁, hw₁, hw₁_ne⟩ := hex_w₁
    have hxw₀ : x₀ ≠ w₀' := fun e ↦ hy₁_ne (hw₀.symm.trans (congrArg (T.π 1) e.symm))
    have hxw₁ : x₀ ≠ w₁ := fun e ↦ hy₁_ne (hw₁.symm.trans (congrArg (T.π 1) e.symm))
    have hx₁w₀ : x₁ ≠ w₀' := fun e ↦ hy₁_ne (hw₀.symm.trans (congrArg (T.π 1) e.symm |>.trans hx₁))
    have hx₁w₁ : x₁ ≠ w₁ := fun e ↦ hy₁_ne (hw₁.symm.trans (congrArg (T.π 1) e.symm |>.trans hx₁))
    let cyc : (fissionGraphOfTree T).supportSimpleGraph.Walk x₀ x₀ :=
      .cons (hadj_diff x₀ w₀' (by change y₀ ≠ T.π 1 w₀; rw [hw₀]; exact hy₁_ne.symm))
        (.cons (hadj_diff w₀' x₁ (by change T.π 1 w₀ ≠ T.π 1 x₁; rw [hw₀, hx₁]; exact hy₁_ne))
          (.cons (hadj_diff x₁ w₁ (by rw [hx₁, hw₁]; exact hy₁_ne.symm))
            (.cons (hadj_diff w₁ x₀ (by rw [hw₁]; exact hy₁_ne)) .nil)))
    have hcyc : cyc.IsCycle :=
      { edges_nodup := by
          dsimp only [cyc]
          simp [hx₁_ne, hx₁_ne.symm, hw₁_ne.symm, hxw₀, hxw₀.symm,
            hxw₁, hxw₁.symm, hx₁w₀.symm, hx₁w₁]
        ne_nil := by dsimp only [cyc]; rintro ⟨⟩
        support_nodup := by
          dsimp only [cyc]
          simp [hx₁_ne, hw₁_ne.symm, hxw₀.symm, hxw₁.symm, hx₁w₀.symm, hx₁w₁] }
    exact ⟨x₀, cyc, hcyc, SimpleGraph.Walk.start_mem_support _⟩
  · have hge3 : 3 ≤ Fintype.card (T.J 2) := by
      rw [← Nat.card_eq_fintype_card]
      have hcard2 : 2 ≤ Nat.card (T.J 2) :=
        T.two_le_card_J_of_le_slope (h := 2) (by change 2 ≤ T.slope; omega)
      omega
    let ef := (Fintype.equivFin (T.J 2)).symm
    let y₁ : T.J 2 := ef ⟨0, by omega⟩
    let y₂ : T.J 2 := ef ⟨1, by omega⟩
    let y₃ : T.J 2 := ef ⟨2, by omega⟩
    have hy12 : y₁ ≠ y₂ := fun e ↦ by have := ef.injective e; cases this
    have hy13 : y₁ ≠ y₃ := fun e ↦ by have := ef.injective e; cases this
    have hy23 : y₂ ≠ y₃ := fun e ↦ by
      have := congrArg Fin.val (ef.injective e); dsimp only at this; omega
    let z₁ : T.J 2 := if y₀ = y₁ then y₂ else y₁
    let z₂ : T.J 2 := if y₀ = y₁ ∨ y₀ = y₂ then y₃ else y₂
    have hz₁_ne : z₁ ≠ y₀ := by
      dsimp only [z₁]
      split_ifs with h
      · rw [h]; exact hy12.symm
      · exact Ne.symm h
    have hz₂_ne : z₂ ≠ y₀ := by
      dsimp only [z₂]
      split_ifs with h
      · rcases h with h | h <;> rw [h]
        · exact hy13.symm
        · exact hy23.symm
      · push Not at h
        exact h.2.symm
    have hz12 : z₁ ≠ z₂ := by
      dsimp only [z₁, z₂]
      split_ifs with h1 h2
      · exact hy23
      · exfalso; exact h2 (Or.inl h1)
      · exact hy13
      · exact hy12
    obtain ⟨w₁, hw₁⟩ := T.surjective_π 1 z₁
    obtain ⟨w₂, hw₂⟩ := T.surjective_π 1 z₂
    let w₁' : (fissionGraphOfTree T).V := w₁
    let w₂' : (fissionGraphOfTree T).V := w₂
    have hxw₁ : x₀ ≠ w₁' := fun e ↦ hz₁_ne (hw₁.symm.trans (congrArg (T.π 1) e.symm))
    have hxw₂ : x₀ ≠ w₂' := fun e ↦ hz₂_ne (hw₂.symm.trans (congrArg (T.π 1) e.symm))
    have hw12 : w₁' ≠ w₂' := fun e ↦ hz12 (hw₁.symm.trans (congrArg (T.π 1) e |>.trans hw₂))
    let cyc : (fissionGraphOfTree T).supportSimpleGraph.Walk x₀ x₀ :=
      .cons (hadj_diff x₀ w₁' (by change y₀ ≠ T.π 1 w₁; rw [hw₁]; exact hz₁_ne.symm))
        (.cons (hadj_diff w₁' w₂' (by change T.π 1 w₁ ≠ T.π 1 w₂; rw [hw₁, hw₂]; exact hz12))
          (.cons (hadj_diff w₂' x₀ (by change T.π 1 w₂ ≠ y₀; rw [hw₂]; exact hz₂_ne)) .nil))
    have hcyc : cyc.IsCycle :=
      { edges_nodup := by
          dsimp only [cyc]
          simp [hxw₁, hxw₁.symm, hxw₂, hxw₂.symm, hw12]
        ne_nil := by dsimp only [cyc]; rintro ⟨⟩
        support_nodup := by
          dsimp only [cyc]
          simp [hxw₁.symm, hxw₂.symm, hw12] }
    exact ⟨x₀, cyc, hcyc, SimpleGraph.Walk.start_mem_support _⟩

/-- In a realized non-star simply-laced supernova graph, the cyclic vertices are precisely
the core vertices (`x.2.val = 0`). -/
theorem isCyclicVertex_supernovaGraphOfCore_iff {G : FissionGraph}
    (hreal : IsRealizedFissionGraph G) (hm : G.maxMult = 1)
    (hnonstar : ¬ IsStarShapedTree G.supportSimpleGraph) (legLen : G.V → ℕ)
    (x : (supernovaGraphOfCore G legLen).V) :
    (supernovaGraphOfCore G legLen).IsCyclicVertex x ↔ x.2.val = 0 := by
  classical
  constructor
  · intro hcyc
    by_contra hm0
    exact not_isCyclicVertex_supernova_leg legLen x.1 x.2 (by omega) hcyc
  · intro hm0
    obtain ⟨u, w, hw, hmem⟩ := isCyclicVertex_of_realized_nonStar hreal hm hnonstar x.1
    let emb : G.supportSimpleGraph →g (supernovaGraphOfCore G legLen).supportSimpleGraph :=
      { toFun := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
        map_rel' := by
          intro a b hadj
          have hne : a ≠ b := G.supportSimpleGraph.ne_of_adj hadj
          change 0 < supernovaMult G legLen ⟨a, ⟨0, _⟩⟩ ⟨b, ⟨0, _⟩⟩
          rw [supernovaMult_def]
          dsimp only
          simp only [hne, and_self, ↓reduceIte]
          exact hadj }
    have hemb_inj : Function.Injective emb :=
      fun a b e ↦ congrArg Sigma.fst e
    rcases x with ⟨xv, xm⟩
    dsimp only at hm0
    have hx_eq : (⟨xv, xm⟩ : (supernovaGraphOfCore G legLen).V) = emb xv :=
      congrArg (Sigma.mk xv) (Fin.ext hm0)
    rw [hx_eq]
    exact ⟨emb u, w.map emb, hw.map hemb_inj,
      by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hmem⟩

private theorem leg_le_of_nonStar_supernovaIso {E₁ E₂ : EquippedFissionGraph}
    (hreal₁ : IsRealizedFissionGraph E₁.toFissionGraph)
    (hreal₂ : IsRealizedFissionGraph E₂.toFissionGraph)
    (hm₁ : E₁.maxMult = 1) (hm₂ : E₂.maxMult = 1)
    (hnonstar₁ : ¬ IsStarShapedTree E₁.supportSimpleGraph)
    (hnonstar₂ : ¬ IsStarShapedTree E₂.supportSimpleGraph)
    (eS : (supernovaGraphOfEquipped E₁).Iso (supernovaGraphOfEquipped E₂)) (v : E₁.V) :
    (E₁.weight v : ℕ) - 1 ≤
      (E₂.weight (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).1 : ℕ) - 1 := by
  classical
  let leg₁ : E₁.V → ℕ := fun u ↦ (E₁.weight u : ℕ) - 1
  let leg₂ : E₂.V → ℕ := fun w ↦ (E₂.weight w : ℕ) - 1
  have hcyc_core₁ : ∀ x : (supernovaGraphOfEquipped E₁).V,
      (supernovaGraphOfEquipped E₁).IsCyclicVertex x ↔ x.2.val = 0 :=
    isCyclicVertex_supernovaGraphOfCore_iff hreal₁ hm₁ hnonstar₁ leg₁
  have hcyc_core₂ : ∀ y : (supernovaGraphOfEquipped E₂).V,
      (supernovaGraphOfEquipped E₂).IsCyclicVertex y ↔ y.2.val = 0 :=
    isCyclicVertex_supernovaGraphOfCore_iff hreal₂ hm₂ hnonstar₂ leg₂
  let w₀ : E₂.V := (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).1
  have hstep_walk : ∀ (r : ℕ) (hr : r ≤ leg₁ v),
      ∃ hr₂ : r ≤ leg₂ w₀,
        eS.equiv ⟨v, ⟨r, Nat.lt_succ_of_le hr⟩⟩ =
          ⟨w₀, ⟨r, Nat.lt_succ_of_le hr₂⟩⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | r₀
      · intro _
        refine ⟨Nat.zero_le _, ?_⟩
        have h0 : (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).2.val = 0 := by
          rw [← hcyc_core₂, ← isCyclicVertex_iff_of_iso eS, hcyc_core₁]
        rcases hev : eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩ with ⟨w, rm⟩
        rw [hev] at h0
        dsimp only at h0
        have hw : w₀ = w := by dsimp only [w₀]; rw [hev]
        subst hw
        exact congrArg (Sigma.mk _) (Fin.ext h0)
      · intro hr
        obtain ⟨hr₂, ihr⟩ := ih r₀ (Nat.lt_succ_self r₀) (Nat.le_of_succ_le hr)
        have hm1 : 0 < (supernovaGraphOfEquipped E₁).mult
            ⟨v, ⟨r₀, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩⟩
            ⟨v, ⟨r₀ + 1, Nat.lt_succ_of_le hr⟩⟩ := by
          change 0 < supernovaMult E₁.toFissionGraph leg₁ _ _
          rw [supernovaMult_def]
          dsimp only
          simp
        rw [← eS.mult_comm, ihr] at hm1
        change 0 < supernovaMult E₂.toFissionGraph leg₂ _ _ at hm1
        rw [supernovaMult_def] at hm1
        dsimp only at hm1
        by_cases hsame_v : w₀ = (eS.equiv ⟨v, ⟨r₀ + 1, Nat.lt_succ_of_le hr⟩⟩).1
        · simp only [hsame_v, ↓reduceIte] at hm1
          rcases hev1 : eS.equiv ⟨v, ⟨r₀ + 1, Nat.lt_succ_of_le hr⟩⟩ with ⟨w₁, rm₁⟩
          rw [hev1] at hsame_v hm1
          dsimp only at hsame_v hm1
          subst hsame_v
          have hstep : r₀ + 1 = rm₁.val ∨ rm₁.val + 1 = r₀ := by
            split_ifs at hm1 with hs
            · exact hs
            · omega
          rcases hstep with hup | hdn
          · have hlt_rm : rm₁.val < leg₂ w₀ + 1 := rm₁.isLt
            have hr₂' : r₀ + 1 ≤ leg₂ w₀ := by omega
            refine ⟨hr₂', ?_⟩
            exact congrArg (Sigma.mk w₀) (Fin.ext hup.symm)
          · exfalso
            obtain ⟨hr_prev, ih_prev⟩ := ih rm₁.val (by omega) (by omega)
            have hrm_eq : (⟨w₀, ⟨rm₁.val, Nat.lt_succ_of_le hr_prev⟩⟩ :
                (supernovaGraphOfEquipped E₂).V) = ⟨w₀, rm₁⟩ :=
              congrArg (Sigma.mk w₀) (Fin.ext rfl)
            have hinj := eS.equiv.injective (hev1.trans (ih_prev.trans hrm_eq).symm)
            have hval := congrArg (fun p : (supernovaGraphOfEquipped E₁).V ↦ p.2.val) hinj
            dsimp only at hval
            omega
        · simp only [hsame_v, ↓reduceIte] at hm1
          exfalso
          split_ifs at hm1 with h0
          · have hcyc := hcyc_core₂ (eS.equiv ⟨v, ⟨r₀ + 1, Nat.lt_succ_of_le hr⟩⟩)
            rw [h0.2] at hcyc
            have hcyc₁ := (isCyclicVertex_iff_of_iso eS
              ⟨v, ⟨r₀ + 1, Nat.lt_succ_of_le hr⟩⟩).mpr (hcyc.mpr rfl)
            rw [hcyc_core₁] at hcyc₁
            dsimp only at hcyc₁
            omega
          · omega
  exact (hstep_walk (leg₁ v) le_rfl).1

/-- **Non-star core uniqueness (`counting.tex:1264–1286`)**: if $E_1, E_2$ are realized
slope-$2$ equipped fission graphs with maximum edge multiplicity $1$ whose underlying graphs are
not star-shaped trees, then any isomorphism between their supernova graphs restricts to a unique
isomorphism of equipped fission graphs $E_1 \cong E_2$. -/
theorem equippedIso_of_nonStar_supernovaIso {E₁ E₂ : EquippedFissionGraph}
    (hreal₁ : IsRealizedFissionGraph E₁.toFissionGraph)
    (hreal₂ : IsRealizedFissionGraph E₂.toFissionGraph)
    (hm₁ : E₁.maxMult = 1) (hm₂ : E₂.maxMult = 1)
    (hnonstar₁ : ¬ IsStarShapedTree E₁.supportSimpleGraph)
    (hnonstar₂ : ¬ IsStarShapedTree E₂.supportSimpleGraph)
    (eS : (supernovaGraphOfEquipped E₁).Iso (supernovaGraphOfEquipped E₂)) :
    ∃ (eC : E₁.toFissionGraph.Iso E₂.toFissionGraph),
      ∀ v : E₁.V, E₂.weight (eC.equiv v) = E₁.weight v := by
  classical
  let leg₁ : E₁.V → ℕ := fun v ↦ (E₁.weight v : ℕ) - 1
  let leg₂ : E₂.V → ℕ := fun v ↦ (E₂.weight v : ℕ) - 1
  have hcyc_core₁ : ∀ x : (supernovaGraphOfEquipped E₁).V,
      (supernovaGraphOfEquipped E₁).IsCyclicVertex x ↔ x.2.val = 0 :=
    isCyclicVertex_supernovaGraphOfCore_iff hreal₁ hm₁ hnonstar₁ leg₁
  have hcyc_core₂ : ∀ y : (supernovaGraphOfEquipped E₂).V,
      (supernovaGraphOfEquipped E₂).IsCyclicVertex y ↔ y.2.val = 0 :=
    isCyclicVertex_supernovaGraphOfCore_iff hreal₂ hm₂ hnonstar₂ leg₂
  have hmap0 : ∀ v : E₁.V, (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).2.val = 0 := by
    intro v
    rw [← hcyc_core₂, ← isCyclicVertex_iff_of_iso eS, hcyc_core₁]
  have hinv0 : ∀ w : E₂.V, (eS.equiv.symm ⟨w, ⟨0, Nat.succ_pos _⟩⟩).2.val = 0 := by
    intro w
    rw [← hcyc_core₁, isCyclicVertex_iff_of_iso eS, Equiv.apply_symm_apply, hcyc_core₂]
  let eqv : E₁.V ≃ E₂.V :=
    { toFun := fun v ↦ (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).1
      invFun := fun w ↦ (eS.equiv.symm ⟨w, ⟨0, Nat.succ_pos _⟩⟩).1
      left_inv := fun v ↦ by
        dsimp only
        have h0 := hmap0 v
        rcases hev : eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩ with ⟨w, r⟩
        rw [hev] at h0
        dsimp only at h0
        have hr0 : r = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
        subst hr0
        have hsymm : eS.equiv.symm ⟨w, ⟨0, Nat.succ_pos _⟩⟩ = ⟨v, ⟨0, Nat.succ_pos _⟩⟩ := by
          rw [← hev, Equiv.symm_apply_apply]
        exact congrArg Sigma.fst hsymm
      right_inv := fun w ↦ by
        dsimp only
        have h0 := hinv0 w
        rcases hew : eS.equiv.symm ⟨w, ⟨0, Nat.succ_pos _⟩⟩ with ⟨v, r⟩
        rw [hew] at h0
        dsimp only at h0
        have hr0 : r = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
        subst hr0
        have happ : eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩ = ⟨w, ⟨0, Nat.succ_pos _⟩⟩ := by
          rw [← hew, Equiv.apply_symm_apply]
        exact congrArg Sigma.fst happ }
  let eC : E₁.toFissionGraph.Iso E₂.toFissionGraph :=
    { equiv := eqv
      mult_comm := fun u v ↦ by
        by_cases huv : u = v
        · subst huv; rw [E₂.loopless, E₁.loopless]
        · have heqv_ne : (eS.equiv ⟨u, ⟨0, Nat.succ_pos _⟩⟩).1 ≠
              (eS.equiv ⟨v, ⟨0, Nat.succ_pos _⟩⟩).1 := eqv.injective.ne huv
          have h := eS.mult_comm ⟨u, ⟨0, Nat.succ_pos _⟩⟩ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
          change supernovaMult E₂.toFissionGraph leg₂ _ _ =
            supernovaMult E₁.toFissionGraph leg₁ _ _ at h
          rw [supernovaMult_def, supernovaMult_def] at h
          dsimp only at h
          simp only [heqv_ne, huv, hmap0 u, hmap0 v, and_self, ↓reduceIte] at h
          exact h }
  refine ⟨eC, fun v ↦ ?_⟩
  have hle₁ : (E₁.weight v : ℕ) - 1 ≤ (E₂.weight (eqv v) : ℕ) - 1 :=
    leg_le_of_nonStar_supernovaIso hreal₁ hreal₂ hm₁ hm₂ hnonstar₁ hnonstar₂ eS v
  have hle₂ : (E₂.weight (eqv v) : ℕ) - 1 ≤
      (E₁.weight (eqv.symm (eqv v)) : ℕ) - 1 :=
    leg_le_of_nonStar_supernovaIso hreal₂ hreal₁ hm₂ hm₁ hnonstar₂ hnonstar₁ eS.symm (eqv v)
  rw [Equiv.symm_apply_apply] at hle₂
  set a₁ : ℕ := (E₁.weight v : ℕ)
  set a₂ : ℕ := (E₂.weight (eqv v) : ℕ)
  have ha₁ : 0 < a₁ := (E₁.weight v).pos
  have ha₂ : 0 < a₂ := (E₂.weight (eqv v)).pos
  have hsub_eq : a₁ - 1 = a₂ - 1 := le_antisymm hle₁ hle₂
  exact Subtype.ext (show a₂ = a₁ by omega)

end Papers.arxiv_2410_23358
