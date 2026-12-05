module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subramanian Arumugam, Suresh Manjanath
   Hegde, Shashanka Kulamarva, "An improved upper bound for the domination number of a graph",
   arXiv:2401.02765v2, https://arxiv.org/abs/2401.02765v2, DOI:
   https://doi.org/10.1007/s12044-025-00850-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Bounds
public import Papers.arxiv_2401_02765.SqrtDomFamily

/-!
# Characterization of Connected Graphs with $\gamma(G) = \lfloor\sqrt{n}\rfloor$

Formalizes the characterization theorem for connected graphs of order $n \ge 4$ satisfying
$\gamma(G) = \lfloor\sqrt{n}\rfloor$ in terms of `Papers.arxiv_2401_02765.IsSqrtDomFamily`,
adapted from Arumugam, Hegde, and Kulamarva (`arXiv:2401.02765v2`).

## Main declarations

- **Domination characterization**:
  `Papers.arxiv_2401_02765.isDominatingSet_inl_sqrtDomGlue`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_dominationNumber_eq_sqrt`,
  `Papers.arxiv_2401_02765.connected_dominationNumber_eq_sqrt_iff`.

## Source correspondence

Corresponds to `Domination.tex` (`arXiv:2401.02765v2`), Theorem 2.3 (lines 221–277).
See `README.md` (`## Formalization Notes`) for details on the repaired Condition `(C)` of
Definition 2.2 and the counterexample witnesses in `CharacterizationWitnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02765

open SimpleGraph

/-! ### 1. Domination Number and Main Characterization Theorem -/

section Characterization

private lemma nat_sqrt_eq_of_card_bounds {k m : ℕ} (hlo : k * (k - 1) ≤ m)
    (hhi : m ≤ k ^ 2 + k) : Nat.sqrt (k + m) = k := by
  refine (Nat.eq_sqrt.mpr ⟨?_, ?_⟩).symm
  · cases k with
    | zero => omega
    | succ k' =>
      have hlo' : (k' + 1) * k' ≤ m := by simpa using hlo
      nlinarith
  · nlinarith

private lemma card_bounds_of_eq_sqrt {k n : ℕ} (hk : k = Nat.sqrt n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * (k - 1) ≤ n - k ∧ n - k ≤ k ^ 2 + k := by
  have hle : k * k ≤ n := hk ▸ Nat.sqrt_le n
  have hlt : n < (k + 1) * (k + 1) := hk ▸ Nat.lt_succ_sqrt n
  have hsum : k + (n - k) = n := Nat.add_sub_cancel' hkn
  have hmul : k * (k - 1) + k = k * k := by
    calc k * (k - 1) + k = k * ((k - 1) + 1) := by ring
      _ = k * k := by rw [Nat.sub_add_cancel hk1]
  refine ⟨by omega, by nlinarith⟩

/-- The `H₁` copy `Set.range Sum.inl` dominates `sqrtDomGlue H₁ H₂ part cross` whenever every
vertex in `V_{k+1}` has at least two neighbors in `H₁`. -/
lemma isDominatingSet_inl_sqrtDomGlue {k : ℕ} {W : Type*}
    (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop)
    (hnone : ∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) :
    (sqrtDomGlue H₁ H₂ part cross).IsDominatingSet
      (Set.range (Sum.inl : Fin k → Fin k ⊕ W)) := by
  intro x hx
  cases x with
  | inl i => exact False.elim (hx ⟨i, rfl⟩)
  | inr w =>
    cases hp : part w with
    | some j => exact ⟨.inl j, ⟨j, rfl⟩, by simp [hp]⟩
    | none =>
      obtain ⟨i, _, _, hcross, _⟩ := hnone w hp
      exact ⟨.inl i, ⟨i, rfl⟩, by simp [hp, hcross]⟩

/-- Any graph built via `Papers.arxiv_2401_02765.sqrtDomGlue` satisfying
`Papers.arxiv_2401_02765.IsSqrtDomConstruction` has domination number equal to
$\lfloor\sqrt{|V(G)|}\rfloor$. -/
theorem sqrtDomGlue_dominationNumber_eq_sqrt {k : ℕ} {W : Type*} [Fintype W]
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph W} {part : W → Option (Fin k)}
    {cross : W → Fin k → Prop} (h : IsSqrtDomConstruction H₁ H₂ part cross) :
    (sqrtDomGlue H₁ H₂ part cross).dominationNumber = Nat.sqrt (Fintype.card (Fin k ⊕ W)) := by
  classical
  rcases h with ⟨⟨hlo, hhi⟩, _, hnone, hC⟩
  have hsqrt : Nat.sqrt (Fintype.card (Fin k ⊕ W)) = k := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact nat_sqrt_eq_of_card_bounds hlo hhi
  rw [hsqrt]
  refine le_antisymm ?_ ?_
  · let D₀ : Finset (Fin k ⊕ W) := Finset.univ.image Sum.inl
    have hD₀ : (sqrtDomGlue H₁ H₂ part cross).IsDominatingSet (D₀ : Set (Fin k ⊕ W)) := by
      have hset : (D₀ : Set (Fin k ⊕ W)) = Set.range (Sum.inl : Fin k → Fin k ⊕ W) := by
        simp [D₀]
      rw [hset]
      exact isDominatingSet_inl_sqrtDomGlue H₁ H₂ part cross hnone
    have hcard : D₀.card = k := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    exact ((sqrtDomGlue H₁ H₂ part cross).dominationNumber_le_of_isDominatingSet hD₀).trans_eq
      hcard
  · by_contra hlt
    have hlt' : (sqrtDomGlue H₁ H₂ part cross).dominationNumber < k := Nat.lt_of_not_ge hlt
    obtain ⟨D, hD, hDcard⟩ :=
      (sqrtDomGlue H₁ H₂ part cross).exists_isDominatingSet_card_eq_dominationNumber
    have hDk : D.card < k := hDcard.symm ▸ hlt'
    let D₁ : Finset (Fin k) := Finset.univ.filter fun i ↦ Sum.inl i ∈ D
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦ Sum.inl i ∉ D
    let S : Finset W := Finset.univ.filter fun w ↦ Sum.inr w ∈ D
    have hleD : D₁.card + S.card ≤ D.card := by
      have hdisj : Disjoint (D₁.image Sum.inl) (S.image Sum.inr) := by
        rw [Finset.disjoint_left]
        rintro _ hx hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, _, hweq⟩ := Finset.mem_image.mp hy
        exact Sum.inl_ne_inr hweq.symm
      have hsubD : D₁.image Sum.inl ∪ S.image Sum.inr ⊆ D := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1; exact (Finset.mem_filter.mp hi).2
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx2; exact (Finset.mem_filter.mp hw).2
      calc D₁.card + S.card
          = (D₁.image Sum.inl).card + (S.image Sum.inr).card := by
            rw [Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective]
        _ = (D₁.image Sum.inl ∪ S.image Sum.inr).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ D.card := Finset.card_le_card hsubD
    have hsumk : D₁.card + I.card = k := by
      simpa [D₁, I] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i ↦ Sum.inl i ∈ D)).trans (Fintype.card_fin k)
    have hSI : S.card < I.card := by omega
    have hSdom : ∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u := by
      intro v hv hvS
      have hvD : Sum.inr v ∉ (D : Set (Fin k ⊕ W)) := fun hm ↦
        hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_coe.mp hm⟩)
      obtain ⟨x, hxD, hadj⟩ := hD (.inr v) hvD
      cases x with
      | inl i =>
        have hiI : i ∉ I := fun hi ↦ (Finset.mem_filter.mp hi).2 (Finset.mem_coe.mp hxD)
        have hvm := (mem_sqrtDomH2SubVerts part cross I v).mp hv
        cases hp : part v with
        | some j => exact False.elim (hiI ((by simpa [hp] using hadj : i = j) ▸
            (by simpa [hp] using hvm : j ∈ I)))
        | none => exact False.elim (hiI ((by simpa [hp] using hvm : ∀ i', cross v i' → i' ∈ I) i
            (by simpa [hp] using hadj)))
      | inr u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_coe.mp hxD⟩, hadj⟩
    have hIsub : I ⊆ (sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I := by
      intro i hiI
      have hiD : Sum.inl i ∉ (D : Set (Fin k ⊕ W)) := fun hm ↦
        (Finset.mem_filter.mp hiI).2 (Finset.mem_coe.mp hm)
      obtain ⟨x, hxD, hadj⟩ := hD (.inl i) hiD
      cases x with
      | inl j =>
        have hjI : j ∉ I := fun hj ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_coe.mp hxD)
        exact Finset.mem_union_right _
          ((mem_sqrtDomComplNbrInH1 H₁ I i).mpr ⟨hiI, j, hjI, H₁.adj_symm hadj⟩)
      | inr w =>
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Finset.mem_coe.mp hxD⟩
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(mem_sqrtDomSetNbrInH1 part cross S i).mpr ⟨w, hwS, by simpa using hadj⟩, hiI⟩)
    have hCle := Finset.card_le_card hIsub
    have hClt := hC I S hSdom hSI
    omega

/-- **Characterization of connected graphs with $\gamma(G) = \lfloor\sqrt{n}\rfloor$** (repaired
Condition `(C)`): a finite connected graph $G$ of order $n \ge 4$ satisfies
$\gamma(G) = \lfloor\sqrt{n}\rfloor$ if and only if $G$ belongs to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem connected_dominationNumber_eq_sqrt_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.dominationNumber = Nat.sqrt (Fintype.card V) ↔ IsSqrtDomFamily G := by
  classical
  refine ⟨fun hdom ↦ ?_, fun hfam ↦ ?_⟩
  · obtain ⟨D₀, hD₀, hD₀card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have hmin := isMinimalDominatingSet_of_dominationNumber hD₀ hD₀card
    let k := G.dominationNumber
    have hk_sqrt : k = Nat.sqrt (Fintype.card V) := hdom
    let eD : Fin k ≃ (D₀ : Set V) :=
      (Fintype.equivFinOfCardEq (by simp [k, hD₀card])).symm
    let R : Finset V := Finset.univ \ D₀
    let W := Fin R.card
    let eR : W ≃ (R : Set V) := (Fintype.equivFinOfCardEq (by simp)).symm
    let H₁ : SimpleGraph (Fin k) :=
      { Adj := fun i j ↦ G.Adj (eD i).1 (eD j).1
        symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
        loopless := ⟨fun i h ↦ G.loopless.irrefl (eD i).1 h⟩ }
    let H₂ : SimpleGraph W :=
      { Adj := fun a b ↦ G.Adj (eR a).1 (eR b).1
        symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
        loopless := ⟨fun a h ↦ G.loopless.irrefl (eR a).1 h⟩ }
    let nbrs : W → Finset (Fin k) := fun w ↦
      Finset.univ.filter fun i : Fin k ↦ G.Adj (eR w).1 (eD i).1
    let part : W → Option (Fin k) := fun w ↦
      if h : ∃ i : Fin k, nbrs w = {i} then some h.choose else none
    let cross : W → Fin k → Prop := fun w i ↦ G.Adj (eR w).1 (eD i).1
    let iso : sqrtDomGlue H₁ H₂ part cross ≃g G :=
      { toFun := Sum.elim (fun i ↦ (eD i).1) (fun w ↦ (eR w).1)
        invFun := fun v ↦
          if hv : v ∈ D₀ then .inl (eD.symm ⟨v, hv⟩)
          else .inr (eR.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
        left_inv := fun x ↦ by
          rcases x with i | w <;> dsimp only <;> split_ifs with h
          · simp only [Sum.elim_inl, Subtype.coe_eta, Equiv.symm_apply_apply]
          · exact False.elim (h (Finset.mem_coe.mp (eD i).2))
          · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_coe.mp (eR w).2)).2 h)
          · simp only [Sum.elim_inr, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun v ↦ by
          dsimp only; split_ifs with h
          · simp only [Sum.elim_inl, Equiv.apply_symm_apply]
          · simp only [Sum.elim_inr, Equiv.apply_symm_apply]
        map_rel_iff' := fun {x y} ↦ by
          have hcross : ∀ (i : Fin k) (w : W),
              (sqrtDomGlue H₁ H₂ part cross).Adj (.inl i) (.inr w) ↔
                G.Adj (eD i).1 (eR w).1 :=
            fun i w ↦ by
              rw [sqrtDomGlue_adj_inl_inr]; dsimp only [part, cross]
              by_cases h1 : ∃ j : Fin k, nbrs w = {j}
              · simp only [h1, ↓reduceDIte]
                rw [← Finset.mem_singleton, ← h1.choose_spec]
                simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
                exact G.adj_comm _ _
              · simp only [h1, ↓reduceDIte]; exact G.adj_comm _ _
          rcases x with i | w <;> rcases y with j | b
          · rfl
          · dsimp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]; exact (hcross i b).symm
          · dsimp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
            rw [G.adj_comm, (sqrtDomGlue H₁ H₂ part cross).adj_comm]; exact (hcross j w).symm
          · rfl }
    have hconstr : IsSqrtDomConstruction H₁ H₂ part cross := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hWcard : Fintype.card W = Fintype.card V - k := by
          rw [Fintype.card_fin, Finset.card_sdiff_of_subset (Finset.subset_univ D₀),
            Finset.card_univ, hD₀card]
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hno_iso : ∀ v : V, ∃ u : V, G.Adj v u := fun v ↦ by
          obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hconn v w
          cases p with
          | nil => exact False.elim (hw rfl)
          | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
        have h2k : 2 * k ≤ Fintype.card V := two_mul_dominationNumber_le_card hno_iso
        have : Nonempty V := hconn.nonempty
        rw [hWcard]
        exact card_bounds_of_eq_sqrt hk_sqrt G.one_le_dominationNumber_of_nonempty (by omega)
      · intro i ⟨j, hij⟩
        obtain ⟨v, hv⟩ := extPrivateNeighborSet_nonempty_of_isMinimalDominatingSet hmin
          (eD i).2 ⟨(eD j).1, (eD j).2, hij⟩
        obtain ⟨hv_notD, hiv_adj, hno_adj⟩ :=
          (PaperLib.SimpleGraph.mem_extPrivateNeighborSet G (eD i).1 v (D₀ : Set V)).mp hv
        have hv_not : v ∉ D₀ := fun hv' ↦ hv_notD (Finset.mem_coe.mpr hv')
        let w : W := eR.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩⟩
        have hwv : (eR w).1 = v := by simp only [w, Equiv.apply_symm_apply]
        have hnbrs_eq : nbrs w = {i} := by
          ext i'; rw [Finset.mem_singleton]
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and, hwv]
          refine ⟨fun hadj ↦ ?_, fun hi' ↦ ?_⟩
          · by_contra hne
            have hne_val : (eD i').1 ≠ (eD i).1 := fun heq ↦ hne (eD.injective (Subtype.ext heq))
            exact hno_adj (eD i').1 (eD i').2 hne_val hadj.symm
          · subst hi'; exact hiv_adj.symm
        have h1 : ∃ j' : Fin k, nbrs w = {j'} := ⟨i, hnbrs_eq⟩
        refine ⟨w, ?_⟩
        dsimp only [part]; simp only [h1, ↓reduceDIte, Option.some.injEq]
        have himem : i ∈ ({h1.choose} : Finset (Fin k)) := by
          rw [← h1.choose_spec, hnbrs_eq]; exact Finset.mem_singleton_self i
        exact (Finset.mem_singleton.mp himem).symm
      · intro w hw
        have hwR : (eR w).1 ∉ (D₀ : Set V) := fun hm ↦
          (Finset.mem_sdiff.mp (Finset.mem_coe.mp (eR w).2)).2 (Finset.mem_coe.mp hm)
        obtain ⟨d, hd, hadj⟩ := hD₀ (eR w).1 hwR
        let i₀ : Fin k := eD.symm ⟨d, hd⟩
        have hi₀ : i₀ ∈ nbrs w := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [i₀, Equiv.apply_symm_apply]; exact hadj⟩
        have hne1 : (nbrs w).card ≠ 1 := fun h1 ↦ by
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          have hex : ∃ j' : Fin k, nbrs w = {j'} := ⟨j, hj⟩
          dsimp only [part] at hw; simp only [hex, ↓reduceDIte] at hw
          exact Option.some_ne_none _ hw
        have hpos : 0 < (nbrs w).card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs w).card)
        exact ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
      · intro I S hSdom hScard
        by_contra hnot
        have hle : I.card ≤
            ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card :=
          Nat.le_of_not_lt hnot
        have heqI : (sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I = I :=
          Finset.eq_of_subset_of_card_le
            (Finset.union_subset Finset.inter_subset_right (sqrtDomComplNbrInH1_subset H₁ I)) hle
        let D' : Finset (Fin k ⊕ W) := S.image Sum.inr ∪ (Finset.univ \ I).image Sum.inl
        have mem_D'_inr : ∀ {w}, w ∈ S → (Sum.inr w : Fin k ⊕ W) ∈ (D' : Set (Fin k ⊕ W)) :=
          fun {w} hw ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
        have mem_D'_inl : ∀ {j}, j ∉ I → (Sum.inl j : Fin k ⊕ W) ∈ (D' : Set (Fin k ⊕ W)) :=
          fun {j} hj ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))
        have hD' : (sqrtDomGlue H₁ H₂ part cross).IsDominatingSet (D' : Set (Fin k ⊕ W)) := by
          intro x hx
          cases x with
          | inl i =>
            have hiI : i ∈ I := by by_contra hi_not; exact hx (mem_D'_inl hi_not)
            rw [← heqI, Finset.mem_union] at hiI
            rcases hiI with hiS | hiC
            · obtain ⟨w, hwS, hmatch⟩ :=
                (mem_sqrtDomSetNbrInH1 part cross S i).mp (Finset.mem_inter.mp hiS).1
              exact ⟨.inr w, mem_D'_inr hwS, by simpa using hmatch⟩
            · obtain ⟨_, j, hjI, hadj⟩ := (mem_sqrtDomComplNbrInH1 H₁ I i).mp hiC
              exact ⟨.inl j, mem_D'_inl hjI, H₁.adj_symm hadj⟩
          | inr w =>
            have hwS : w ∉ S := fun hw ↦ hx (mem_D'_inr hw)
            by_cases hwV : w ∈ sqrtDomH2SubVerts part cross I
            · obtain ⟨u, huS, hadj⟩ := hSdom w hwV hwS
              exact ⟨.inr u, mem_D'_inr huS, hadj⟩
            · have hvm := mt (mem_sqrtDomH2SubVerts part cross I w).mpr hwV
              cases hp : part w with
              | some j => exact ⟨.inl j, mem_D'_inl (by simpa [hp] using hvm), by simp [hp]⟩
              | none =>
                have hnotall : ¬ ∀ i, cross w i → i ∈ I := by simpa [hp] using hvm
                push Not at hnotall
                obtain ⟨i, hcross, hiI⟩ := hnotall
                exact ⟨.inl i, mem_D'_inl hiI, by simp [hp, hcross]⟩
        have hD'card : D'.card < k := by
          have hcard_le : D'.card ≤ (S.image (Sum.inr : W → Fin k ⊕ W)).card +
              ((Finset.univ \ I).image (Sum.inl : Fin k → Fin k ⊕ W)).card :=
            Finset.card_union_le _ _
          have hSimg : (S.image (Sum.inr : W → Fin k ⊕ W)).card ≤ S.card := Finset.card_image_le
          have hIimg : ((Finset.univ \ I).image (Sum.inl : Fin k → Fin k ⊕ W)).card ≤
              (Finset.univ \ I).card := Finset.card_image_le
          have hdiff : (Finset.univ \ I).card = k - I.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
              Fintype.card_fin]
          have hI_le : I.card ≤ k := by simpa using I.card_le_univ
          omega
        have hdom_glue := (sqrtDomGlue H₁ H₂ part cross).dominationNumber_le_of_isDominatingSet hD'
        rw [iso.dominationNumber_eq] at hdom_glue
        change k ≤ D'.card at hdom_glue
        omega
    exact ⟨k, W, inferInstance, H₁, H₂, part, cross, hconstr, ⟨iso.symm⟩⟩
  · rcases hfam with ⟨k, W, instW, H₁, H₂, part, cross, hconstr, ⟨e⟩⟩
    rw [e.dominationNumber_eq, e.card_eq]
    exact sqrtDomGlue_dominationNumber_eq_sqrt hconstr

end Characterization

end Papers.arxiv_2401_02765
