module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2401_02315.Defs

/-!
# Classification and Degree Bounds for Two- and Three-Flip Sequences

Full characterization of $2$-flip sequences $(b, r)$, the constructive upper bound on the minimum
$2$-flip order $h(b, r)$, and the quadratic upper bound $a_3 < 2 a_1^2$ for $3$-flip sequences
$(a_1, a_2, a_3)$ from Section 1 of `arXiv:2401.02315`. All declarations live inside
`namespace Papers.«arxiv-2401.02315»`.

## Main declarations

- **Two-flip sequence characterization and extremal order bound**:
  `bounds_of_isTwoFlipSeq`, `exists_twoFlipGraph_of_bounds`, `minFlipOrder_twoFlip_le_oldBound`,
  `isTwoFlipSeq_iff`.
- **Three-flip sequence quadratic degree bound**:
  `threeFlipSeq_last_lt_two_mul_sq`.

## Source correspondence

Section 1 (`sections/section1.tex`) of `arXiv:2401.02315v3`:
- Theorem 1.1 (`RBClassification`, `sections/section1.tex:45`): `bounds_of_isTwoFlipSeq`,
  `exists_twoFlipGraph_of_bounds`, `isTwoFlipSeq_iff`.
- Theorem 1.2 (`oldBound`, `sections/section1.tex:51`): `minFlipOrder_twoFlip_le_oldBound`.
- Theorem 1.3 (`3colour_bound`, `sections/section1.tex:61`): `threeFlipSeq_last_lt_two_mul_sq`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph


section DoubleCounting

private lemma sum_openNbhdColorCount_eq_sum_pairs {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (C : G.EdgeLabeling (Fin k)) (f : Fin k → ℤ)
    (S : Finset (V × G.edgeSet))
    (hS_mem : ∀ p : V × G.edgeSet, p ∈ S ↔ ∀ u ∈ p.2.1, G.Adj p.1 u) :
    (∑ v : V, ∑ j : Fin k, f j * (openNbhdColorCount C v j : ℤ)) =
      ∑ p ∈ S, f (C p.2) := by
  classical
  have hS : (∑ p ∈ S, f (C p.2)) =
      ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ u ∈ e.1, G.Adj v u), f (C e) := by
    rw [Finset.sum_sigma' (s := (Finset.univ : Finset V))
      (t := fun v ↦ Finset.univ.filter fun e : G.edgeSet ↦ ∀ u ∈ e.1, G.Adj v u)
      (f := fun _ e ↦ f (C e))]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [hS_mem] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simpa using h
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.1, q.2), (hS_mem _).mpr hq, rfl⟩
    · intro _ _
      rfl
  rw [hS]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let Sv : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ ∀ u ∈ e.1, G.Adj v u
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Sv) (t := (Finset.univ : Finset (Fin k)))
    (g := C) (f := fun e ↦ f (C e)) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard : (Sv.filter fun e ↦ C e = j).card = openNbhdColorCount C v j := by
    rw [openNbhdColorCount_def, inducedColorCount_def]
    have himg : ((Sv.filter fun e ↦ C e = j).image Subtype.val : Set (Sym2 V)) =
        colorInducedEdges C (G.neighborSet v) j := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Sv,
          mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          SimpleGraph.mem_neighborSet]
        constructor
        · rintro ⟨⟨e₀, he₀⟩, ⟨hadj, hcol⟩, rfl⟩
          have hadj' : G.Adj v x ∧ G.Adj v y := by simpa [Sym2.mem_iff] using hadj
          exact ⟨⟨he₀, hcol⟩, hadj'⟩
        · rintro ⟨⟨hadj, hcol⟩, hvx, hvy⟩
          refine ⟨⟨s(x, y), hadj⟩, ⟨?_, hcol⟩, rfl⟩
          simpa [Sym2.mem_iff] using And.intro hvx hvy
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum_eq : (∑ e ∈ Sv.filter (fun e ↦ C e = j), f (C e)) =
      (Sv.filter (fun e ↦ C e = j)).card • f j := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2 ▸ rfl
  rw [← hcard, mul_comm, ← nsmul_eq_mul]
  convert hsum_eq.symm

private lemma fiber_pairs_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (C : G.EdgeLabeling (Fin k)) (f : Fin k → ℤ)
    (S : Finset (V × G.edgeSet))
    (hS_mem : ∀ p : V × G.edgeSet, p ∈ S ↔ ∀ u ∈ p.2.1, G.Adj p.1 u)
    (triOfPair : V × G.edgeSet → Finset V)
    (htri_mem : ∀ p u, u ∈ triOfPair p ↔ u = p.1 ∨ u ∈ p.2.1)
    {T : Finset V} (hT : T ∈ let _ := Classical.propDecidable; G.cliqueFinset 3)
    [DecidablePred (fun p : V × G.edgeSet ↦ triOfPair p = T)] :
    ∃ a b c : V, ∃ (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c),
      T = {a, b, c} ∧
      (∑ p ∈ S.filter (fun p ↦ triOfPair p = T), f (C p.2)) =
        f (C ⟨s(b, c), hbc⟩) + f (C ⟨s(a, c), hac⟩) + f (C ⟨s(a, b), hab⟩) := by
  classical
  have hT' : G.IsNClique 3 T := by
    simpa [mem_cliqueFinset_iff] using hT
  rw [is3Clique_iff] at hT'
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT'
  refine ⟨a, b, c, hab, hac, hbc, rfl, ?_⟩
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have hne_bc : b ≠ c := hbc.ne
  let p₁ : V × G.edgeSet := (a, ⟨s(b, c), hbc⟩)
  let p₂ : V × G.edgeSet := (b, ⟨s(a, c), hac⟩)
  let p₃ : V × G.edgeSet := (c, ⟨s(a, b), hab⟩)
  have hset : S.filter (fun p ↦ triOfPair p = ({a, b, c} : Finset V)) = {p₁, p₂, p₃} := by
    ext p
    rw [Finset.mem_filter, hS_mem]
    rcases p with ⟨v, ⟨e, he⟩⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, p₁, p₂, p₃]
      constructor
      · rintro ⟨⟨hvx, hvy⟩, htri⟩
        have hxy : G.Adj x y := he
        have hmem_tri : ∀ u, u ∈ ({a, b, c} : Finset V) ↔ u = v ∨ u = x ∨ u = y := by
          intro u
          rw [← htri, htri_mem]
          simp [Sym2.mem_iff]
        have hv_mem : v ∈ ({a, b, c} : Finset V) := (hmem_tri v).mpr (Or.inl rfl)
        have hx_mem : x ∈ ({a, b, c} : Finset V) := (hmem_tri x).mpr (Or.inr (Or.inl rfl))
        have hy_mem : y ∈ ({a, b, c} : Finset V) := (hmem_tri y).mpr (Or.inr (Or.inr rfl))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem hx_mem hy_mem
        have hx_ne : x ≠ v := hvx.ne'
        have hy_ne : y ≠ v := hvy.ne'
        rcases hv_mem with rfl | rfl | rfl
        · left
          refine ⟨rfl, Subtype.ext ?_⟩
          rcases hx_mem with rfl | rfl | rfl
          · exact (hx_ne rfl).elim
          · rcases hy_mem with rfl | rfl | rfl
            · exact (hy_ne rfl).elim
            · exact (hxy.ne rfl).elim
            · rfl
          · rcases hy_mem with rfl | rfl | rfl
            · exact (hy_ne rfl).elim
            · exact Sym2.eq_swap
            · exact (hxy.ne rfl).elim
        · right; left
          refine ⟨rfl, Subtype.ext ?_⟩
          rcases hx_mem with rfl | rfl | rfl
          · rcases hy_mem with rfl | rfl | rfl
            · exact (hxy.ne rfl).elim
            · exact (hy_ne rfl).elim
            · rfl
          · exact (hx_ne rfl).elim
          · rcases hy_mem with rfl | rfl | rfl
            · exact Sym2.eq_swap
            · exact (hy_ne rfl).elim
            · exact (hxy.ne rfl).elim
        · right; right
          refine ⟨rfl, Subtype.ext ?_⟩
          rcases hx_mem with rfl | rfl | rfl
          · rcases hy_mem with rfl | rfl | rfl
            · exact (hxy.ne rfl).elim
            · rfl
            · exact (hy_ne rfl).elim
          · rcases hy_mem with rfl | rfl | rfl
            · exact Sym2.eq_swap
            · exact (hxy.ne rfl).elim
            · exact (hy_ne rfl).elim
          · exact (hx_ne rfl).elim
      · rintro (⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩)
        · have heq' : s(x, y) = s(b, c) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨hab, hac⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]
          · refine ⟨⟨hac, hab⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]; tauto
        · have heq' : s(x, y) = s(a, c) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨hab.symm, hbc⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]; tauto
          · refine ⟨⟨hbc, hab.symm⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]; tauto
        · have heq' : s(x, y) = s(a, b) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨hac.symm, hbc.symm⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]; tauto
          · refine ⟨⟨hbc.symm, hac.symm⟩, ?_⟩
            ext u; rw [htri_mem]; simp only [Finset.mem_insert, Finset.mem_singleton,
              Sym2.mem_iff]; tauto
  rw [hset]
  have h12 : p₁ ≠ p₂ := fun h ↦ hne_ab (congrArg Prod.fst h)
  have h13 : p₁ ≠ p₃ := fun h ↦ hne_ac (congrArg Prod.fst h)
  have h23 : p₂ ≠ p₃ := fun h ↦ hne_bc (congrArg Prod.fst h)
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  ring

private lemma wedge_fiber_card_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (C : G.EdgeLabeling (Fin k))
    (W₀ : Finset (Σ _ : V, Finset V))
    (hW₀ : ∀ u s, (⟨u, s⟩ : Σ _ : V, Finset V) ∈ W₀ ↔
      (∀ x ∈ s, (C.labelGraph 0).Adj u x) ∧ s.card = 2)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    [DecidablePred (fun w : Σ _ : V, Finset V ↦ insert w.1 w.2 = ({a, b, c} : Finset V))] :
    (W₀.filter (fun w : Σ _ : V, Finset V ↦ insert w.1 w.2 = ({a, b, c} : Finset V))).card =
      (if C ⟨s(b, c), hbc⟩ = 0 ∧ C ⟨s(a, c), hac⟩ = 0 then 1 else 0) +
      (if C ⟨s(b, c), hbc⟩ = 0 ∧ C ⟨s(a, b), hab⟩ = 0 then 1 else 0) +
      (if C ⟨s(a, c), hac⟩ = 0 ∧ C ⟨s(a, b), hab⟩ = 0 then 1 else 0) := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have hne_bc : b ≠ c := hbc.ne
  let w₁ : Σ u : V, Finset V := ⟨a, {b, c}⟩
  let w₂ : Σ u : V, Finset V := ⟨b, {a, c}⟩
  let w₃ : Σ u : V, Finset V := ⟨c, {a, b}⟩
  have hsub : W₀.filter (fun w ↦ insert w.1 w.2 = ({a, b, c} : Finset V)) =
      ({w₁, w₂, w₃} : Finset (Σ u : V, Finset V)).filter (· ∈ W₀) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hins⟩
      refine ⟨?_, hw⟩
      rcases w with ⟨u, s⟩
      have hw' := (hW₀ u s).mp hw
      have hu_not_mem : u ∉ s := fun hu ↦ (C.labelGraph 0).ne_of_adj (hw'.1 u hu) rfl
      have hs_eq : s = ({a, b, c} : Finset V).erase u := by
        rw [← hins, Finset.erase_insert hu_not_mem]
      have hu_mem : u ∈ ({a, b, c} : Finset V) := by
        rw [← hins]; exact Finset.mem_insert_self u s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · left
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only [w₁]
        rw [hs_eq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      · right; left
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only [w₂]
        rw [hs_eq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      · right; right
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only [w₃]
        rw [hs_eq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
    · rintro ⟨rfl | rfl | rfl, hw⟩
      · refine ⟨hw, ?_⟩
        ext x; simp only [w₁, Finset.mem_insert, Finset.mem_singleton]
      · refine ⟨hw, ?_⟩
        ext x; simp only [w₂, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨hw, ?_⟩
        ext x; simp only [w₃, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hsub, Finset.card_filter]
  have hw12 : w₁ ≠ w₂ := fun h ↦ hne_ab (congrArg Sigma.fst h)
  have hw13 : w₁ ≠ w₃ := fun h ↦ hne_ac (congrArg Sigma.fst h)
  have hw23 : w₂ ≠ w₃ := fun h ↦ hne_bc (congrArg Sigma.fst h)
  rw [Finset.sum_insert (by simp [hw12, hw13]), Finset.sum_insert (by simp [hw23]),
    Finset.sum_singleton]
  have hm₁ : w₁ ∈ W₀ ↔ C ⟨s(a, c), hac⟩ = 0 ∧ C ⟨s(a, b), hab⟩ = 0 := by
    rw [hW₀]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      EdgeLabeling.labelGraph_adj, Finset.card_pair hne_bc, and_true]
    exact ⟨fun ⟨⟨_, hcb⟩, ⟨_, hcc⟩⟩ ↦ ⟨hcc, hcb⟩,
      fun ⟨hcc, hcb⟩ ↦ ⟨⟨hab, hcb⟩, ⟨hac, hcc⟩⟩⟩
  have hm₂ : w₂ ∈ W₀ ↔ C ⟨s(b, c), hbc⟩ = 0 ∧ C ⟨s(a, b), hab⟩ = 0 := by
    rw [hW₀]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      EdgeLabeling.labelGraph_adj, Finset.card_pair hne_ac, and_true]
    have hswap : (⟨s(b, a), hab.symm⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ :=
      Subtype.ext Sym2.eq_swap
    exact ⟨fun ⟨⟨_, hba⟩, ⟨_, hbc'⟩⟩ ↦ ⟨hbc', hswap ▸ hba⟩,
      fun ⟨hbc', hab'⟩ ↦ ⟨⟨hab.symm, hswap ▸ hab'⟩, ⟨hbc, hbc'⟩⟩⟩
  have hm₃ : w₃ ∈ W₀ ↔ C ⟨s(b, c), hbc⟩ = 0 ∧ C ⟨s(a, c), hac⟩ = 0 := by
    rw [hW₀]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      EdgeLabeling.labelGraph_adj, Finset.card_pair hne_ab, and_true]
    have hswap1 : (⟨s(c, b), hbc.symm⟩ : G.edgeSet) = ⟨s(b, c), hbc⟩ :=
      Subtype.ext Sym2.eq_swap
    have hswap2 : (⟨s(c, a), hac.symm⟩ : G.edgeSet) = ⟨s(a, c), hac⟩ :=
      Subtype.ext Sym2.eq_swap
    exact ⟨fun ⟨⟨_, hca⟩, ⟨_, hcb⟩⟩ ↦ ⟨hswap1 ▸ hcb, hswap2 ▸ hca⟩,
      fun ⟨hbc', hac'⟩ ↦ ⟨⟨hac.symm, hswap2 ▸ hac'⟩, ⟨hbc.symm, hswap1 ▸ hbc'⟩⟩⟩
  simp only [hm₁, hm₂, hm₃]
  omega

private lemma sum_weighted_openNbhdColorCount_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (C : G.EdgeLabeling (Fin k))
    (f : Fin k → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (hstep : ∀ c₁ c₂ c₃ : Fin k, f c₁ + f c₂ + f c₃ ≤ M *
      ((if c₁ = 0 ∧ c₂ = 0 then (1 : ℤ) else 0) +
       (if c₁ = 0 ∧ c₃ = 0 then 1 else 0) +
       (if c₂ = 0 ∧ c₃ = 0 then 1 else 0))) :
    (∑ v : V, ∑ j : Fin k, f j * (openNbhdColorCount C v j : ℤ)) ≤
      M * ∑ v : V, ((labelDegree C 0 v).choose 2 : ℤ) := by
  classical
  let S : Finset (V × G.edgeSet) :=
    Finset.univ.filter fun p ↦ ∀ u ∈ p.2.1, G.Adj p.1 u
  have hS_mem : ∀ p : V × G.edgeSet, p ∈ S ↔ ∀ u ∈ p.2.1, G.Adj p.1 u := by
    intro p; simp [S]
  rw [sum_openNbhdColorCount_eq_sum_pairs C f S hS_mem]
  let triOfPair : V × G.edgeSet → Finset V :=
    fun p ↦ Finset.univ.filter fun u ↦ u = p.1 ∨ u ∈ p.2.1
  have htri_mem : ∀ p u, u ∈ triOfPair p ↔ u = p.1 ∨ u ∈ p.2.1 := by
    intro p u; simp [triOfPair]
  have hmaps : ∀ p ∈ S, triOfPair p ∈ G.cliqueFinset 3 := by
    intro ⟨v, ⟨e, he⟩⟩ hp
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [hS_mem] at hp
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hp
      have hxy : G.Adj x y := he
      have htri : triOfPair (v, ⟨s(x, y), he⟩) = {v, x, y} := by
        ext u; simp [triOfPair]
      rw [mem_cliqueFinset_iff, htri, is3Clique_triple_iff]
      exact ⟨hp.1, hp.2, hxy⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := G.cliqueFinset 3)
    (g := triOfPair) (f := fun p ↦ f (C p.2)) hmaps
  rw [← hfib]
  let W₀ : Finset (Σ u : V, Finset V) :=
    Finset.univ.sigma fun u : V ↦ ((C.labelGraph 0).neighborFinset u).powersetCard 2
  have hW₀ : ∀ u s, (⟨u, s⟩ : Σ u : V, Finset V) ∈ W₀ ↔
      (∀ x ∈ s, (C.labelGraph 0).Adj u x) ∧ s.card = 2 := by
    intro u s
    simp [W₀, Finset.mem_powersetCard, Finset.subset_iff]
  let W₀Tri : Finset (Σ u : V, Finset V) :=
    W₀.filter fun w ↦ insert w.1 w.2 ∈ G.cliqueFinset 3
  have htri_le : ∀ T ∈ G.cliqueFinset 3,
      (∑ p ∈ S.filter (fun p ↦ triOfPair p = T), f (C p.2)) ≤
        M * ((W₀Tri.filter (fun w ↦ insert w.1 w.2 = T)).card : ℤ) := by
    intro T hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl, heq⟩ :=
      fiber_pairs_eq_three C f S hS_mem triOfPair htri_mem hT
    have hwcard := wedge_fiber_card_eq C W₀ hW₀ hab hac hbc
    have hfilt_eq : W₀Tri.filter (fun w ↦ insert w.1 w.2 = ({a, b, c} : Finset V)) =
        W₀.filter (fun w ↦ insert w.1 w.2 = ({a, b, c} : Finset V)) := by
      ext w
      simp only [W₀Tri, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hw, _⟩, heq'⟩; exact ⟨hw, heq'⟩
      · rintro ⟨hw, heq'⟩; exact ⟨⟨hw, heq'.symm ▸ hT⟩, heq'⟩
    rw [heq, hfilt_eq, hwcard]
    push_cast
    exact hstep (C ⟨s(b, c), hbc⟩) (C ⟨s(a, c), hac⟩) (C ⟨s(a, b), hab⟩)
  calc
    ∑ T ∈ G.cliqueFinset 3, ∑ p ∈ S.filter (fun p ↦ triOfPair p = T), f (C p.2)
      ≤ ∑ T ∈ G.cliqueFinset 3, M * ((W₀Tri.filter (fun w ↦ insert w.1 w.2 = T)).card : ℤ) :=
        Finset.sum_le_sum htri_le
    _ = M * ∑ T ∈ G.cliqueFinset 3, ((W₀Tri.filter (fun w ↦ insert w.1 w.2 = T)).card : ℤ) := by
        rw [← Finset.mul_sum]
    _ = M * (W₀Tri.card : ℤ) := by
        have hfib_w : W₀Tri.card =
            ∑ T ∈ G.cliqueFinset 3, (W₀Tri.filter (fun w ↦ insert w.1 w.2 = T)).card :=
          Finset.card_eq_sum_card_fiberwise fun w hw ↦ (Finset.mem_filter.mp hw).2
        congr 1
        exact_mod_cast hfib_w.symm
    _ ≤ M * (W₀.card : ℤ) := by
        gcongr
        exact Finset.filter_subset _ _
    _ = M * ∑ v : V, ((labelDegree C 0 v).choose 2 : ℤ) := by
        congr 1
        norm_cast
        simp only [W₀, Finset.card_sigma, Finset.card_powersetCard,
          SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [labelDegree_eq_degree C 0 v]

end DoubleCounting

section NecessaryBounds

/-- Necessary degree inequalities for a $2$-flip sequence `(b, r)`: we have
`3 ≤ b`, `b < r`, and `r ≤ (b + 1).choose 2 - 1`. -/
theorem bounds_of_isTwoFlipSeq {b r : ℕ} (h : IsFlipSeq ![b, r]) :
    3 ≤ b ∧ b < r ∧ r ≤ (b + 1).choose 2 - 1 := by
  classical
  rw [isFlipSeq_iff] at h
  obtain ⟨V, _, hne, G, hG⟩ := h
  rw [isFlipGraph_iff] at hG
  rcases hG with ⟨_, hmono, _, hfin, _, C, hC⟩
  rw [isFlipColoring_iff] at hC
  have hbr : b < r := by simpa using hmono (show (0 : Fin 2) < 1 by decide)
  have hflip : ∀ v : V, closedNbhdColorCount C v 1 < closedNbhdColorCount C v 0 :=
    fun v ↦ hC.2 v (show (0 : Fin 2) < 1 by decide)
  have hdeg0 : ∀ v : V, labelDegree C 0 v = b := fun v ↦ hC.1 0 v
  have hdeg1 : ∀ v : V, labelDegree C 1 v = r := fun v ↦ hC.1 1 v
  have hstep : ∀ c₁ c₂ c₃ : Fin 2,
      (![(1 : ℤ), -1] c₁) + (![(1 : ℤ), -1] c₂) + (![(1 : ℤ), -1] c₃) ≤
        1 * ((if c₁ = 0 ∧ c₂ = 0 then (1 : ℤ) else 0) +
             (if c₁ = 0 ∧ c₃ = 0 then 1 else 0) +
             (if c₂ = 0 ∧ c₃ = 0 then 1 else 0)) := by
    intro c₁ c₂ c₃
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> decide
  have hdc := sum_weighted_openNbhdColorCount_le C ![1, -1] 1 zero_le_one hstep
  have hlhs_v : ∀ v : V,
      ((closedNbhdColorCount C v 0 : ℤ) - closedNbhdColorCount C v 1) =
        ((openNbhdColorCount C v 0 : ℤ) - openNbhdColorCount C v 1) + ((b : ℤ) - r) := by
    intro v
    rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 0,
      closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 1, hdeg0 v, hdeg1 v]
    push_cast
    ring
  have hlhs_ge : (Fintype.card V : ℤ) ≤
      ∑ v : V, ((openNbhdColorCount C v 0 : ℤ) - openNbhdColorCount C v 1) +
        (Fintype.card V : ℤ) * ((b : ℤ) - r) := by
    calc
      (Fintype.card V : ℤ)
        = ∑ _v : V, (1 : ℤ) := by simp
      _ ≤ ∑ v : V, ((closedNbhdColorCount C v 0 : ℤ) - closedNbhdColorCount C v 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hv := hflip v
          omega
      _ = ∑ v : V, ((openNbhdColorCount C v 0 : ℤ) - openNbhdColorCount C v 1) +
            (Fintype.card V : ℤ) * ((b : ℤ) - r) := by
          simp_rw [hlhs_v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdc' : ∑ v : V, ((openNbhdColorCount C v 0 : ℤ) - openNbhdColorCount C v 1) ≤
      (Fintype.card V : ℤ) * (b.choose 2 : ℤ) := by
    calc
      ∑ v : V, ((openNbhdColorCount C v 0 : ℤ) - openNbhdColorCount C v 1)
        = ∑ v : V, ∑ j : Fin 2, ![1, -1] j * (openNbhdColorCount C v j : ℤ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [Fin.sum_univ_two, sub_eq_add_neg]
      _ ≤ 1 * ∑ v : V, ((labelDegree C 0 v).choose 2 : ℤ) := hdc
      _ = (Fintype.card V : ℤ) * (b.choose 2 : ℤ) := by
          simp [hdeg0]
  have hcard_pos : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hpascal : (b + 1).choose 2 = b + b.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hcomb : (Fintype.card V : ℤ) * (r + 1 : ℤ) ≤
      (Fintype.card V : ℤ) * (((b + 1).choose 2 : ℕ) : ℤ) := by
    rw [hpascal]
    push_cast
    nlinarith
  have hr_lt : r < (b + 1).choose 2 := by
    have hle : (r + 1 : ℤ) ≤ ((b + 1).choose 2 : ℕ) :=
      le_of_mul_le_mul_left hcomb hcard_pos
    omega
  have hr_le : r ≤ (b + 1).choose 2 - 1 := Nat.le_sub_one_of_lt hr_lt
  have hb3 : 3 ≤ b := by
    by_contra hb_lt
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      simp_all [Nat.choose]; omega
  exact ⟨hb3, hbr, hr_le⟩

/-- Any $3$-flip sequence `(a₁, a₂, a₃)` satisfies the quadratic bound `a₃ < 2 * a₁ ^ 2`. -/
theorem threeFlipSeq_last_lt_two_mul_sq {a₁ a₂ a₃ : ℕ} (h : IsFlipSeq ![a₁, a₂, a₃]) :
    a₃ < 2 * a₁ ^ 2 := by
  classical
  rw [isFlipSeq_iff] at h
  obtain ⟨V, _, hne, G, hG⟩ := h
  rw [isFlipGraph_iff] at hG
  rcases hG with ⟨_, hmono, hpos, hfin, _, C, hC⟩
  rw [isFlipColoring_iff] at hC
  have ha12 : a₁ < a₂ := by simpa using hmono (show (0 : Fin 3) < 1 by decide)
  have ha23 : a₂ < a₃ := by simpa using hmono (show (1 : Fin 3) < 2 by decide)
  have ha1_pos : 0 < a₁ := hpos 0
  have he01 : ∀ v : V, closedNbhdColorCount C v 1 < closedNbhdColorCount C v 0 :=
    fun v ↦ hC.2 v (show (0 : Fin 3) < 1 by decide)
  have he12 : ∀ v : V, closedNbhdColorCount C v 2 < closedNbhdColorCount C v 1 :=
    fun v ↦ hC.2 v (show (1 : Fin 3) < 2 by decide)
  have hdeg0 : ∀ v : V, labelDegree C 0 v = a₁ := fun v ↦ hC.1 0 v
  have hdeg1 : ∀ v : V, labelDegree C 1 v = a₂ := fun v ↦ hC.1 1 v
  have hdeg2 : ∀ v : V, labelDegree C 2 v = a₃ := fun v ↦ hC.1 2 v
  have hstep : ∀ c₁ c₂ c₃ : Fin 3,
      (![(2 : ℤ), -1, -1] c₁) + (![(2 : ℤ), -1, -1] c₂) + (![(2 : ℤ), -1, -1] c₃) ≤
        3 * ((if c₁ = 0 ∧ c₂ = 0 then (1 : ℤ) else 0) +
             (if c₁ = 0 ∧ c₃ = 0 then 1 else 0) +
             (if c₂ = 0 ∧ c₃ = 0 then 1 else 0)) := by
    intro c₁ c₂ c₃
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> decide
  have hdc := sum_weighted_openNbhdColorCount_le C ![2, -1, -1] 3 (by norm_num) hstep
  have hlhs_v : ∀ v : V,
      (2 * (closedNbhdColorCount C v 0 : ℤ) -
        closedNbhdColorCount C v 1 - closedNbhdColorCount C v 2) =
      (2 * (openNbhdColorCount C v 0 : ℤ) -
        openNbhdColorCount C v 1 - openNbhdColorCount C v 2) +
        (2 * (a₁ : ℤ) - a₂ - a₃) := by
    intro v
    rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 0,
      closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 1,
      closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 2,
      hdeg0 v, hdeg1 v, hdeg2 v]
    push_cast
    ring
  have hlhs_ge : 3 * (Fintype.card V : ℤ) ≤
      ∑ v : V, (2 * (openNbhdColorCount C v 0 : ℤ) -
        openNbhdColorCount C v 1 - openNbhdColorCount C v 2) +
        (Fintype.card V : ℤ) * (2 * (a₁ : ℤ) - a₂ - a₃) := by
    calc
      3 * (Fintype.card V : ℤ)
        = ∑ _v : V, (3 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ v : V, (2 * (closedNbhdColorCount C v 0 : ℤ) -
            closedNbhdColorCount C v 1 - closedNbhdColorCount C v 2) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h1 := he01 v
          have h2 := he12 v
          omega
      _ = ∑ v : V, (2 * (openNbhdColorCount C v 0 : ℤ) -
            openNbhdColorCount C v 1 - openNbhdColorCount C v 2) +
            (Fintype.card V : ℤ) * (2 * (a₁ : ℤ) - a₂ - a₃) := by
          simp_rw [hlhs_v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdc' : ∑ v : V, (2 * (openNbhdColorCount C v 0 : ℤ) -
        openNbhdColorCount C v 1 - openNbhdColorCount C v 2) ≤
      3 * (Fintype.card V : ℤ) * (a₁.choose 2 : ℤ) := by
    calc
      ∑ v : V, (2 * (openNbhdColorCount C v 0 : ℤ) -
          openNbhdColorCount C v 1 - openNbhdColorCount C v 2)
        = ∑ v : V, ∑ j : Fin 3, ![2, -1, -1] j * (openNbhdColorCount C v j : ℤ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [Fin.sum_univ_three]
          ring
      _ ≤ 3 * ∑ v : V, ((labelDegree C 0 v).choose 2 : ℤ) := hdc
      _ = 3 * (Fintype.card V : ℤ) * (a₁.choose 2 : ℤ) := by
          simp [hdeg0, mul_assoc, mul_left_comm]
  have hcard_pos : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcomb : (Fintype.card V : ℤ) * (3 + a₂ + a₃ : ℤ) ≤
      (Fintype.card V : ℤ) * (2 * a₁ + 3 * (a₁.choose 2 : ℤ)) := by
    nlinarith
  have hle : (3 + a₂ + a₃ : ℤ) ≤ 2 * a₁ + 3 * (a₁.choose 2 : ℤ) :=
    le_of_mul_le_mul_left hcomb hcard_pos
  have hchoose : 2 * (a₁.choose 2) = a₁ * (a₁ - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self a₁ |>.two_dvd
  have hle_nat : 3 + a₂ + a₃ ≤ 2 * a₁ + 3 * (a₁.choose 2) := by exact_mod_cast hle
  have h2le : 6 + 2 * a₂ + 2 * a₃ ≤ 4 * a₁ + 3 * (a₁ * (a₁ - 1)) := by
    calc
      6 + 2 * a₂ + 2 * a₃ = 2 * (3 + a₂ + a₃) := by ring
      _ ≤ 2 * (2 * a₁ + 3 * (a₁.choose 2)) := by omega
      _ = 4 * a₁ + 3 * (2 * (a₁.choose 2)) := by ring
      _ = 4 * a₁ + 3 * (a₁ * (a₁ - 1)) := by rw [hchoose]
  have hsq : a₁ * (a₁ - 1) + a₁ = a₁ ^ 2 := by
    cases a₁ with
    | zero => omega
    | succ m =>
      simp only [Nat.add_one_sub_one]
      ring
  nlinarith

end NecessaryBounds

section OldBoundConstruction

private lemma t_bounds_of_twoFlip_params {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1) :
    let t := Nat.floor ((5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2)
    4 ≤ t ∧ t ≤ b + 1 ∧ r - b < (t - 1).choose 2 := by
  intro t
  have hrad_ge : (9 : ℝ) ≤ 1 + 8 * ((r : ℝ) - b) := by
    have : (1 : ℝ) ≤ (r : ℝ) - b := by
      have : b + 1 ≤ r := hbr
      exact_mod_cast (by omega : (1 : ℤ) ≤ (r : ℤ) - b)
    linarith
  have hrad_nonneg : (0 : ℝ) ≤ 1 + 8 * ((r : ℝ) - b) := by linarith
  have hsqrt_ge : (3 : ℝ) ≤ Real.sqrt (1 + 8 * ((r : ℝ) - b)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hx_ge : (4 : ℝ) ≤ (5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2 := by linarith
  have hx_nonneg : (0 : ℝ) ≤ (5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2 := by linarith
  have ht_ge : 4 ≤ t := Nat.le_floor (by exact_mod_cast hx_ge)
  have hchoose_b : 2 * (b.choose 2) = b * (b - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self b |>.two_dvd
  have hpascal : (b + 1).choose 2 = b + b.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hrb_lt_choose : r - b < b.choose 2 := by
    omega
  have hrb_2 : 2 * (r - b) + 1 ≤ b * (b - 1) := by
    omega
  have hrad_lt : 1 + 8 * ((r : ℝ) - b) < (2 * (b : ℝ) - 1) ^ 2 := by
    have h2 : 8 * ((r : ℝ) - b) + 4 ≤ 4 * ((b : ℝ) * ((b : ℝ) - 1)) := by
      have hb1 : (1 : ℕ) ≤ b := by omega
      have hcast : 2 * ((r : ℝ) - b) + 1 ≤ (b : ℝ) * ((b : ℝ) - 1) := by
        have hnat : ((2 * (r - b) + 1 : ℕ) : ℝ) ≤ ((b * (b - 1) : ℕ) : ℝ) := by
          exact_mod_cast hrb_2
        have hrb_cast : ((r - b : ℕ) : ℝ) = (r : ℝ) - b := by
          rw [Nat.cast_sub hbr.le]
        have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub hb1]; norm_num
        push_cast [hrb_cast, hb_cast] at hnat
        exact hnat
      linarith
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    nlinarith
  have hsqrt_lt : Real.sqrt (1 + 8 * ((r : ℝ) - b)) < 2 * (b : ℝ) - 1 := by
    have hb_pos : (0 : ℝ) < 2 * (b : ℝ) - 1 := by
      have : (3 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    exact (Real.sqrt_lt' hb_pos).mpr hrad_lt
  have hx_lt : (5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2 < (b : ℝ) + 2 := by linarith
  have ht_lt : t < b + 2 := by
    rw [Nat.floor_lt hx_nonneg]
    exact_mod_cast hx_lt
  have ht_le : t ≤ b + 1 := Nat.lt_succ_iff.mp ht_lt
  have hx_lt_t : (5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2 < (t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hsqrt_lt_t : Real.sqrt (1 + 8 * ((r : ℝ) - b)) < 2 * (t : ℝ) - 3 := by linarith
  have ht_pos_r : (0 : ℝ) < 2 * (t : ℝ) - 3 := by
    have : (4 : ℝ) ≤ t := by exact_mod_cast ht_ge
    linarith
  have hrad_lt_t : 1 + 8 * ((r : ℝ) - b) < (2 * (t : ℝ) - 3) ^ 2 :=
    (Real.sqrt_lt' ht_pos_r).mp hsqrt_lt_t
  have hreal_ineq : 2 * ((r : ℝ) - b) < ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
    nlinarith
  have hnat_ineq : 2 * (r - b) < (t - 1) * (t - 2) := by
    have ht1 : 1 ≤ t := by omega
    have ht2 : 2 ≤ t := by omega
    have hcast : ((2 * (r - b) : ℕ) : ℝ) < (((t - 1) * (t - 2) : ℕ) : ℝ) := by
      have hrb_cast : ((r - b : ℕ) : ℝ) = (r : ℝ) - b := by rw [Nat.cast_sub hbr.le]
      have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1]; norm_num
      have ht2_cast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub ht2]; norm_num
      push_cast
      rw [hrb_cast, ht1_cast, ht2_cast]
      exact hreal_ineq
    exact_mod_cast hcast
  have hchoose_t : 2 * ((t - 1).choose 2) = (t - 1) * (t - 2) := by
    have ht_eq : (t - 1) - 1 = t - 2 := by omega
    rw [Nat.choose_two_right, ht_eq, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self (t - 1) |>.two_dvd
  have hrb_lt_t : r - b < (t - 1).choose 2 := by omega
  exact ⟨ht_ge, ht_le, hrb_lt_t⟩

private def oldBoundGraph (M t : ℕ) : SimpleGraph (Bool × Fin M × Fin t) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) ∨
    (u.1 ≠ v.1 ∧ u.2.2 = v.2.2)
  symm := ⟨by
    rintro u v (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨hne, _⟩
    · exact hne rfl
    · exact hne rfl⟩

private lemma oldBoundGraph_adj {M t : ℕ} (u v : Bool × Fin M × Fin t) :
    (oldBoundGraph M t).Adj u v ↔
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) ∨
      (u.1 ≠ v.1 ∧ u.2.2 = v.2.2) :=
  Iff.rfl

private def oldBoundColorAux (M t r : ℕ) (u v : Bool × Fin M × Fin t) : Fin 2 :=
  if u.1 = v.1 then 0
  else if u.1 = false then (if (v.2.1.1 + M - u.2.1.1) % M < r then 1 else 0)
  else (if (u.2.1.1 + M - v.2.1.1) % M < r then 1 else 0)

private lemma oldBoundColorAux_symm (M t r : ℕ) (u v : Bool × Fin M × Fin t) :
    oldBoundColorAux M t r v u = oldBoundColorAux M t r u v := by
  unfold oldBoundColorAux
  cases hu : u.1 <;> cases hv : v.1 <;> simp

private def oldBoundLabeling (M t r : ℕ) :
    (oldBoundGraph M t).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ oldBoundColorAux M t r u v)
    (fun u v _ ↦ oldBoundColorAux_symm M t r u v)

private lemma fin_sub_val_eq_mod {M : ℕ} (i j : Fin M) :
    (j - i).val = (j.val + M - i.val) % M := by
  rw [Fin.sub_def]
  change (M - i.val + j.val) % M = (j.val + M - i.val) % M
  congr 1
  omega

private lemma cross_filter_card {M r : ℕ} (hr : r ≤ M) (s : Bool) (i : Fin M) :
    (Finset.univ.filter fun j : Fin M ↦
      (if s = false then (j.val + M - i.val) % M < r
       else (i.val + M - j.val) % M < r)).card = r := by
  have hM_pos : 0 < M := Fin.pos i
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcount : ∀ e : Fin M ≃ Fin M,
      (Finset.univ.filter fun j : Fin M ↦ (e j).val < r).card = r := by
    intro e
    have himg : (Finset.univ.filter fun j : Fin M ↦ (e j).val < r).image e =
        Finset.univ.filter fun k : Fin M ↦ k.val < r := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj,
        fun hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩⟩
    rw [← Finset.card_image_of_injective _ e.injective, himg]
    have himg2 : (Finset.univ.filter fun k : Fin M ↦ k.val < r) =
        Finset.univ.image (Fin.castLE hr) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
    rw [himg2, Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]
  cases s
  · convert hcount (Equiv.subRight i) using 2
    ext j
    simp [fin_sub_val_eq_mod]
  · convert hcount (Equiv.subLeft i) using 2
    ext j
    simp [fin_sub_val_eq_mod]

private lemma oldBoundGraph_isFlipGraph {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1) :
    let t := Nat.floor ((5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2)
    let M := r + b + 1 - t
    IsFlipGraph (oldBoundGraph M t) ![b, r] := by
  classical
  intro t M
  have htb := t_bounds_of_twoFlip_params hb hbr hr
  have ht4 : 4 ≤ t := htb.1
  have ht_le : t ≤ b + 1 := htb.2.1
  have hrb_lt : r - b < (t - 1).choose 2 := htb.2.2
  have ht_pos : 0 < t := by omega
  have hM_ge_r : r ≤ M := by dsimp [M]; omega
  have hM_pos : 0 < M := by omega
  have hM_add : M + (t - 1) = r + b := by dsimp [M]; omega
  have hne : Nonempty (Bool × Fin M × Fin t) := ⟨(false, ⟨0, hM_pos⟩, ⟨0, ht_pos⟩)⟩
  rw [isFlipGraph_iff]
  refine ⟨le_rfl, ?_, ?_, inferInstance, hne, oldBoundLabeling M t r, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> simp <;> omega
  let C := oldBoundLabeling M t r
  have hdeg1 : ∀ v : Bool × Fin M × Fin t, labelDegree C 1 v = r := by
    intro ⟨s, i, c⟩
    rw [labelDegree_def]
    let S₁ : Finset (Bool × Fin M × Fin t) :=
      (Finset.univ.filter fun j : Fin M ↦
        (if s = false then (j.val + M - i.val) % M < r
         else (i.val + M - j.val) % M < r)).image (fun j ↦ (!s, j, c))
    have hinj : Function.Injective (fun j : Fin M ↦ (!s, j, c)) := fun _ _ h ↦
      congrArg (fun x ↦ x.2.1) h
    have hcoe : (S₁ : Set (Bool × Fin M × Fin t)) = (C.labelGraph 1).neighborSet (s, i, c) := by
      ext ⟨s', j, c'⟩
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq, mem_neighborSet,
        EdgeLabeling.labelGraph_adj, oldBoundGraph_adj, S₁]
      constructor
      · rintro ⟨j₀, hj₀, hmk⟩
        have hs' : (!s) = s' := congrArg Prod.fst hmk
        have hj' : j₀ = j := congrArg (fun x ↦ x.2.1) hmk
        have hc' : c = c' := congrArg (fun x ↦ x.2.2) hmk
        have hnot : s ≠ s' := by rw [← hs']; cases s <;> decide
        have hadj : (oldBoundGraph M t).Adj (s, i, c) (s', j, c') := Or.inr ⟨hnot, hc'⟩
        refine ⟨hadj, ?_⟩
        change oldBoundColorAux M t r (s, i, c) (s', j, c') = 1
        cases s
        · simp only [ite_true] at hj₀
          rw [← hj']
          simp [oldBoundColorAux, hnot, hj₀]
        · simp only [Bool.true_eq_false, ite_false] at hj₀
          rw [← hj']
          simp [oldBoundColorAux, hnot, hj₀]
      · rintro ⟨hadj, hcol⟩
        change oldBoundColorAux M t r (s, i, c) (s', j, c') = 1 at hcol
        rcases hadj with ⟨hs_eq, _, _⟩ | ⟨hs_ne, hc_eq⟩
        · unfold oldBoundColorAux at hcol
          simp [hs_eq] at hcol
        · have hs' : s' = (!s) := by cases s <;> cases s' <;> simp_all
          refine ⟨j, ?_, Prod.ext hs'.symm (Prod.ext rfl hc_eq)⟩
          cases s
          · simp only [ite_true]
            by_contra hcond
            simp [oldBoundColorAux, hs_ne, hcond] at hcol
          · simp only [Bool.true_eq_false, ite_false]
            by_contra hcond
            simp [oldBoundColorAux, hs_ne, hcond] at hcol
    rw [← hcoe, Set.ncard_coe_finset]
    simp only [S₁, Finset.card_image_of_injective _ hinj]
    exact cross_filter_card hM_ge_r s i
  have hdeg_tot : ∀ v : Bool × Fin M × Fin t,
      ((oldBoundGraph M t).neighborSet v).ncard = b + r := by
    intro ⟨s, i, c⟩
    let A : Finset (Bool × Fin M × Fin t) :=
      (Finset.univ.filter fun c' : Fin t ↦ c' ≠ c).image (fun c' ↦ (s, i, c'))
    let B : Finset (Bool × Fin M × Fin t) :=
      Finset.univ.image (fun j : Fin M ↦ (!s, j, c))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      rcases hxA with ⟨_, _, rfl⟩
      rcases hxB with ⟨_, hmk⟩
      have hfst : s = (!s) := (congrArg Prod.fst hmk).symm
      cases s <;> simp at hfst
    have hcoe : ((A ∪ B : Finset (Bool × Fin M × Fin t)) : Set (Bool × Fin M × Fin t)) =
        (oldBoundGraph M t).neighborSet (s, i, c) := by
      ext ⟨s', j, c'⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.coe_image, Finset.coe_filter,
        Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        mem_neighborSet, oldBoundGraph_adj, A, B]
      constructor
      · rintro (⟨c₀, hc₀, hmk⟩ | ⟨j₀, hmk⟩)
        · have hs' : s = s' := congrArg Prod.fst hmk
          have hj' : i = j := congrArg (fun x ↦ x.2.1) hmk
          have hc' : c₀ = c' := congrArg (fun x ↦ x.2.2) hmk
          exact Or.inl ⟨hs', hj', fun h ↦ hc₀ (hc'.trans h.symm)⟩
        · have hs' : (!s) = s' := congrArg Prod.fst hmk
          have hc' : c = c' := congrArg (fun x ↦ x.2.2) hmk
          exact Or.inr ⟨by rw [← hs']; cases s <;> decide, hc'⟩
      · rintro (⟨rfl, rfl, hne⟩ | ⟨hne, rfl⟩)
        · exact Or.inl ⟨c', hne.symm, rfl⟩
        · refine Or.inr ⟨j, Prod.ext ?_ rfl⟩
          cases s <;> cases s' <;> simp_all
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
    have hA_card : A.card = t - 1 := by
      have hinj : Function.Injective (fun c' : Fin t ↦ (s, i, c')) := fun x y h ↦
        congrArg (fun z ↦ z.2.2) h
      rw [Finset.card_image_of_injective _ hinj,
        show (Finset.univ.filter fun c' : Fin t ↦ c' ≠ c) = Finset.univ.erase c by
          ext c'; simp, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
    have hB_card : B.card = M := by
      have hinj : Function.Injective (fun j : Fin M ↦ (!s, j, c)) := fun x y h ↦
        congrArg (fun z ↦ z.2.1) h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [hA_card, hB_card, add_comm, hM_add, Nat.add_comm]
  have hdeg0 : ∀ v : Bool × Fin M × Fin t, labelDegree C 0 v = b := by
    intro v
    have hsum := sum_labelDegree_eq_degree C v
    rw [Fin.sum_univ_two, hdeg1 v, hdeg_tot v] at hsum
    omega
  have hopen1 : ∀ v : Bool × Fin M × Fin t, openNbhdColorCount C v 1 = 0 := by
    intro ⟨s, i, c⟩
    rw [openNbhdColorCount_def, inducedColorCount_def]
    have hempty : colorInducedEdges C ((oldBoundGraph M t).neighborSet (s, i, c)) 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with
      | _ u w =>
        rw [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj] at he
        rcases he with ⟨⟨hadj, hcol⟩, hsub⟩
        change oldBoundColorAux M t r u w = 1 at hcol
        have hu := hsub u (Sym2.mem_mk_left u w)
        have hw := hsub w (Sym2.mem_mk_right u w)
        simp only [mem_neighborSet, oldBoundGraph_adj] at hu hw
        rcases hu with ⟨hu_s, _, hu_c⟩ | ⟨hu_s, hu_c⟩ <;>
          rcases hw with ⟨hw_s, _, hw_c⟩ | ⟨hw_s, hw_c⟩
        · unfold oldBoundColorAux at hcol
          simp [hu_s.symm.trans hw_s] at hcol
        · rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact hw_s (hu_s.trans h1)
          · exact hu_c (hw_c.trans h2.symm)
        · rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact hu_s (hw_s.trans h1.symm)
          · exact hw_c (hu_c.trans h2)
        · have huw : u.1 = w.1 := by
            cases hs : s <;> cases hu1 : u.1 <;> cases hw1 : w.1 <;> simp_all
          rcases hadj with ⟨_, _, hne⟩ | ⟨hne, _⟩
          · exact hne (hu_c.symm.trans hw_c)
          · exact hne huw
    rw [hempty, Set.ncard_empty]
  have hopen0 : ∀ v : Bool × Fin M × Fin t, openNbhdColorCount C v 0 = (t - 1).choose 2 := by
    intro ⟨s, i, c⟩
    rw [openNbhdColorCount_def, inducedColorCount_def]
    let f : {c' : Fin t // c' ≠ c} ↪ (Bool × Fin M × Fin t) :=
      ⟨fun c' ↦ (s, i, c'.1), fun a b h ↦ Subtype.ext (congrArg (fun x ↦ x.2.2) h)⟩
    have himg : colorInducedEdges C ((oldBoundGraph M t).neighborSet (s, i, c)) 0 =
        f.sym2Map '' (⊤ : SimpleGraph {c' : Fin t // c' ≠ c}).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u w =>
        simp only [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          SimpleGraph.mem_neighborSet, oldBoundGraph_adj, Set.mem_image, ne_eq]
        constructor
        · rintro ⟨⟨hadj, _⟩, hu, hw⟩
          have hAB : ∀ x : Bool × Fin M × Fin t,
              ((s = x.1 ∧ i = x.2.1 ∧ c ≠ x.2.2) ∨ (s ≠ x.1 ∧ c = x.2.2)) →
              ∀ y : Bool × Fin M × Fin t,
              ((s = y.1 ∧ i = y.2.1 ∧ c ≠ y.2.2) ∨ (s ≠ y.1 ∧ c = y.2.2)) →
              (oldBoundGraph M t).Adj x y →
              s = x.1 ∧ i = x.2.1 ∧ c ≠ x.2.2 := by
            intro x hx y hy hxy
            rcases hx with hxA | ⟨hxs, hxc⟩
            · exact hxA
            · rcases hy with ⟨hys, _, hyc⟩ | ⟨hys, hyc⟩
              · rcases hxy with ⟨h1, _, _⟩ | ⟨_, h2⟩
                · exact False.elim (hxs (hys.trans h1.symm))
                · exact False.elim (hyc (hxc.trans h2))
              · have hxy1 : x.1 = y.1 := by
                  cases hs : s <;> cases hx1 : x.1 <;> cases hy1 : y.1 <;> simp_all
                rcases hxy with ⟨_, _, hne⟩ | ⟨hne, _⟩
                · exact False.elim (hne (hxc.symm.trans hyc))
                · exact False.elim (hne hxy1)
          obtain ⟨hu1, hu2, hu3⟩ := hAB u hu w hw hadj
          have hadj_sym : (oldBoundGraph M t).Adj w u :=
            Or.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, Ne.symm h3⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, h2.symm⟩) hadj
          obtain ⟨hw1, hw2, hw3⟩ := hAB w hw u hu hadj_sym
          have hne : (⟨u.2.2, hu3.symm⟩ : {c' : Fin t // c' ≠ c}) ≠ ⟨w.2.2, hw3.symm⟩ := by
            intro h
            have huc : u.2.2 = w.2.2 := congrArg Subtype.val h
            have hue : u = w := Prod.ext (hu1.symm.trans hw1) (Prod.ext (hu2.symm.trans hw2) huc)
            exact (oldBoundGraph M t).ne_of_adj hadj hue
          refine ⟨s(⟨u.2.2, hu3.symm⟩, ⟨w.2.2, hw3.symm⟩), by simpa using hne, ?_⟩
          simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, f]
          have hu_eq : (s, i, u.2.2) = u := Prod.ext hu1 (Prod.ext hu2 rfl)
          have hw_eq : (s, i, w.2.2) = w := Prod.ext hw1 (Prod.ext hw2 rfl)
          change s((s, i, u.2.2), (s, i, w.2.2)) = s(u, w)
          rw [hu_eq, hw_eq]
        · rintro ⟨e₀, he₀, he₀'⟩
          induction e₀ using Sym2.inductionOn with
          | _ c₁ c₂ =>
            have he₀_ne : c₁ ≠ c₂ := by simpa using he₀
            have hne : c₁.1 ≠ c₂.1 := fun h ↦ he₀_ne (Subtype.ext h)
            have hadj12 : (oldBoundGraph M t).Adj (s, i, c₁.1) (s, i, c₂.1) :=
              Or.inl ⟨rfl, rfl, hne⟩
            have hcol12 : C ⟨s((s, i, c₁.1), (s, i, c₂.1)), hadj12⟩ = 0 := by
              change oldBoundColorAux M t r (s, i, c₁.1) (s, i, c₂.1) = 0
              unfold oldBoundColorAux
              simp
            simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff, f] at he₀'
            rcases he₀' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hadj12, hcol12⟩, Or.inl ⟨rfl, rfl, Ne.symm c₁.2⟩,
                Or.inl ⟨rfl, rfl, Ne.symm c₂.2⟩⟩
            · have hadj21 : (oldBoundGraph M t).Adj (s, i, c₂.1) (s, i, c₁.1) := hadj12.symm
              have hcol21 : C ⟨s((s, i, c₂.1), (s, i, c₁.1)), hadj21⟩ = 0 := by
                have hswap : (⟨s((s, i, c₂.1), (s, i, c₁.1)), hadj21⟩ :
                    (oldBoundGraph M t).edgeSet) =
                    ⟨s((s, i, c₁.1), (s, i, c₂.1)), hadj12⟩ := Subtype.ext Sym2.eq_swap
                exact hswap ▸ hcol12
              exact ⟨⟨hadj21, hcol21⟩, Or.inl ⟨rfl, rfl, Ne.symm c₂.2⟩,
                Or.inl ⟨rfl, rfl, Ne.symm c₁.2⟩⟩
    rw [himg, Set.ncard_image_of_injective _ f.sym2Map.injective,
      ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph {c' : Fin t // c' ≠ c}),
      Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have hcard_sub : Fintype.card {c' : Fin t // c' ≠ c} = t - 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun c' : Fin t ↦ c' ≠ c) =
        Finset.univ.erase c by ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_fin]
    rw [hcard_sub]
  rw [isFlipColoring_iff]
  refine ⟨fun j v ↦ ?_, fun v i j hij ↦ ?_⟩
  · fin_cases j
    · exact hdeg0 v
    · exact hdeg1 v
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · change closedNbhdColorCount C v 1 < closedNbhdColorCount C v 0
      rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 1,
        closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v 0,
        hdeg1 v, hdeg0 v, hopen1 v, hopen0 v]
      omega
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- Existence of a `(b, r)`-flip graph whenever `3 ≤ b`, `b < r`, and `r ≤ (b + 1).choose 2 - 1`. -/
theorem exists_twoFlipGraph_of_bounds {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1) : IsFlipSeq ![b, r] :=
  IsFlipSeq.of_isFlipGraph (oldBoundGraph_isFlipGraph hb hbr hr)

/-- Upper bound on the minimum order $h(b, r)$ of a `(b, r)`-flip graph for
`3 ≤ b < r ≤ (b + 1).choose 2 - 1`. -/
theorem minFlipOrder_twoFlip_le_oldBound {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ (b + 1).choose 2 - 1) :
    let t := Nat.floor ((5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2)
    minFlipOrder ![b, r] ≤ 2 * (r + b + 1 - t) * t := by
  intro t
  have hcard : Nat.card (Bool × Fin (r + b + 1 - t) × Fin t) = 2 * (r + b + 1 - t) * t := by
    simp [mul_assoc]
  have hle := minFlipOrder_le_card (oldBoundGraph_isFlipGraph hb hbr hr)
  change minFlipOrder ![b, r] ≤ Nat.card (Bool × Fin (r + b + 1 - t) × Fin t) at hle
  rw [hcard] at hle
  exact hle

/-- Full characterization of $2$-flip sequences: `(b, r)` is a $2$-flip sequence if and only if
`3 ≤ b`, `b < r`, and `r ≤ (b + 1).choose 2 - 1`. -/
theorem isTwoFlipSeq_iff {b r : ℕ} :
    IsFlipSeq ![b, r] ↔ 3 ≤ b ∧ b < r ∧ r ≤ (b + 1).choose 2 - 1 :=
  ⟨bounds_of_isTwoFlipSeq, fun ⟨hb, hbr, hr⟩ ↦ exists_twoFlipGraph_of_bounds hb hbr hr⟩

end OldBoundConstruction


end Papers.arxiv_2401_02315
