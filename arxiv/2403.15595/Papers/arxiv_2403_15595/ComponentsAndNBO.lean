module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.GeneralProperties

import TauCeti.Topology.ConnectedComponents

/-!
# Interior-Subset Inheritance, Open-Neighborhood Characterizations, and Component Unions

Formalizes Note L325–327, `\label{lemanbo}` (with
Claim L583), and `\label{component}` of `arXiv:2403.15595v1` under standard Lean
axioms.

## Main declarations
- **Singleton & meager hyperspaces**: `meagerNwc`, `meagerNb`, `meagerNbStar`, `meagerShore`,
  `meagerNc`, `definicionesmagras`, `singleton_mem_ccHyperspace_one_iff_isP1Point`–
  `singleton_mem_nscHyperspace_one_iff_isP5Point`.
- **Inheritance & characterizations**: `intaba`, `continuumThickening`,
  `exists_compactsLeComponents_dense_continuumThickening`, `isDegQo_iff_forall_finite_open`,
  `lemanbo`, `lemanbo_compactsLeComponents`, `lemacc`, `lemacc_compactsLeComponents`.
- **Component unions**: `isUnionOfComponents_iff`, `component_cc`, `component_nwc`,
  `component_nc`, `component`, `component_of_sUnion`.

## Source correspondence & errata
- `arXiv:2403.15595v1`: Note L325–327, `\label{component}`. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2403_15595
open Set Function TopologicalSpace

/-! ### Part 1: $P1$–$P5$ Singleton Bridges and Meager Degree-$1$ Hyperspaces
(`main.tex` L325–331) -/

section SingletonAndMeagerDefs
variable (X : Type*) [TopologicalSpace X]

/-- Classical meager hyperspace $NWC(X)$ of meager compacts with $1$-$Q2$ complement. -/
def meagerNwc : Set (NonemptyCompacts X) := {A ∈ meagerCompacts X | IsDegQ2 ↥(A : Set X)ᶜ 1}
lemma meagerNwc_def : meagerNwc X = {A ∈ meagerCompacts X | IsDegQ2 ↥(A : Set X)ᶜ 1} := by rfl
/-- Classical meager hyperspace $NB(F_1(X))$ of meager compacts with $1$-$Q3$ complement. -/
def meagerNb : Set (NonemptyCompacts X) := {A ∈ meagerCompacts X | IsDegQ3 ↥(A : Set X)ᶜ 1}
lemma meagerNb_def : meagerNb X = {A ∈ meagerCompacts X | IsDegQ3 ↥(A : Set X)ᶜ 1} := by rfl
/-- Classical meager hyperspace $NB^*(F_1(X))$ of meager compacts with $1$-$Q4$ complement. -/
def meagerNbStar : Set (NonemptyCompacts X) := {A ∈ meagerCompacts X | IsDegQ4 ↥(A : Set X)ᶜ 1}
lemma meagerNbStar_def :
    meagerNbStar X = {A ∈ meagerCompacts X | IsDegQ4 ↥(A : Set X)ᶜ 1} := by rfl
/-- Classical meager shore hyperspace $S(X)$ of meager compacts with $1$-$Q5$ complement. -/
def meagerShore : Set (NonemptyCompacts X) := {A ∈ meagerCompacts X | IsDegQ5 ↥(A : Set X)ᶜ 1}
lemma meagerShore_def : meagerShore X = {A ∈ meagerCompacts X | IsDegQ5 ↥(A : Set X)ᶜ 1} := by rfl
/-- Classical meager non-cut hyperspace $NC(X)$ of meager compacts with $\le 1$ complement
component. -/
def meagerNc : Set (NonemptyCompacts X) :=
  {A ∈ meagerCompacts X | ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ 1}
lemma meagerNc_def : meagerNc X =
    {A ∈ meagerCompacts X | ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ 1} := by rfl
end SingletonAndMeagerDefs

section SingletonAndMeagerAPI
variable {X : Type*} [TopologicalSpace X]

@[simp, grind =] lemma mem_meagerNwc_iff {A : NonemptyCompacts X} :
    A ∈ meagerNwc X ↔ A ∈ meagerCompacts X ∧ IsDegQ2 ↥(A : Set X)ᶜ 1 := by rw [meagerNwc_def]; rfl
@[simp, grind =] lemma mem_meagerNb_iff {A : NonemptyCompacts X} :
    A ∈ meagerNb X ↔ A ∈ meagerCompacts X ∧ IsDegQ3 ↥(A : Set X)ᶜ 1 := by rw [meagerNb_def]; rfl
@[simp, grind =] lemma mem_meagerNbStar_iff {A : NonemptyCompacts X} :
    A ∈ meagerNbStar X ↔ A ∈ meagerCompacts X ∧ IsDegQ4 ↥(A : Set X)ᶜ 1 := by
  rw [meagerNbStar_def]; rfl
@[simp, grind =] lemma mem_meagerShore_iff {A : NonemptyCompacts X} :
    A ∈ meagerShore X ↔ A ∈ meagerCompacts X ∧ IsDegQ5 ↥(A : Set X)ᶜ 1 := by
  rw [meagerShore_def]; rfl
@[simp, grind =] lemma mem_meagerNc_iff {A : NonemptyCompacts X} :
    A ∈ meagerNc X ↔
      A ∈ meagerCompacts X ∧ ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ 1 := by
  rw [meagerNc_def]; rfl

omit [TopologicalSpace X] in
private lemma singleton_ne_univ_of_nontrivial [Nontrivial X] (p : X) : ({p} : Set X) ≠ univ := by
  intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((mem_singleton_iff.mp (h ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (h ▸ mem_univ b)).symm)

/-- In a nontrivial space $X$, $\{p\} \in CC_1(X)$ iff $p$ is a $P1$ point. -/
theorem singleton_mem_ccHyperspace_one_iff_isP1Point [Nontrivial X] (p : X) :
    ({p} : NonemptyCompacts X) ∈ ccHyperspace X 1 ↔ IsP1Point X p := by
  simp [isP1Point_iff, singleton_ne_univ_of_nontrivial p]
/-- In a nontrivial space $X$, $\{p\} \in NWC_1(X)$ iff $p$ is a $P2$ point. -/
theorem singleton_mem_nwcHyperspace_one_iff_isP2Point [Nontrivial X] (p : X) :
    ({p} : NonemptyCompacts X) ∈ nwcHyperspace X 1 ↔ IsP2Point X p := by
  simp [isP2Point_iff, singleton_ne_univ_of_nontrivial p]
/-- In a nontrivial space $X$, $\{p\} \in NB_1^*(X)$ iff $p$ is a $P3$ point. -/
theorem singleton_mem_nbStarHyperspace_one_iff_isP3Point [Nontrivial X] (p : X) :
    ({p} : NonemptyCompacts X) ∈ nbStarHyperspace X 1 ↔ IsP3Point X p := by
  simp [isP3Point_iff, singleton_ne_univ_of_nontrivial p]
/-- In a nontrivial space $X$, $\{p\} \in S_1(X)$ iff $p$ is a $P4$ point. -/
theorem singleton_mem_shoreHyperspace_one_iff_isP4Point [Nontrivial X] (p : X) :
    ({p} : NonemptyCompacts X) ∈ shoreHyperspace X 1 ↔ IsP4Point X p := by
  simp [isP4Point_iff, singleton_ne_univ_of_nontrivial p]
/-- In a nontrivial space $X$, $\{p\} \in NSC_1(X)$ iff $p$ is a $P5$ point. -/
theorem singleton_mem_nscHyperspace_one_iff_isP5Point [Nontrivial X] (p : X) :
    ({p} : NonemptyCompacts X) ∈ nscHyperspace X 1 ↔ IsP5Point X p := by
  simp [isP5Point_iff, singleton_ne_univ_of_nontrivial p]

private lemma coe_ne_univ_of_mem_meagerCompacts [Nonempty X] {A : NonemptyCompacts X}
    (hA : A ∈ meagerCompacts X) : (A : Set X) ≠ univ := fun hu ↦ by
  have h0 := mem_meagerCompacts_iff.mp hA; rw [hu, interior_univ] at h0
  exact univ_nonempty.ne_empty h0
private lemma meager_inter_iff [Nonempty X] {A : NonemptyCompacts X} {P : Prop} :
    (A ∈ meagerCompacts X ∧ P) ↔ ((A : Set X) = univ ∨ P) ∧ A ∈ meagerCompacts X :=
  ⟨fun ⟨hm, hP⟩ ↦ ⟨Or.inr hP, hm⟩,
    fun ⟨h, hm⟩ ↦ ⟨hm, h.resolve_left (coe_ne_univ_of_mem_meagerCompacts hm)⟩⟩

/-- In a nonempty space $X$, `meagerNwc X` equals `nwcHyperspace X 1 ∩ meagerCompacts X`. -/
theorem meagerNwc_eq [Nonempty X] : meagerNwc X = nwcHyperspace X 1 ∩ meagerCompacts X := by
  ext A; rw [mem_meagerNwc_iff, mem_inter_iff, mem_nwcHyperspace_iff]; exact meager_inter_iff
/-- In a nonempty space $X$, `meagerNb X` equals `nbHyperspace X 1 ∩ meagerCompacts X`. -/
theorem meagerNb_eq [Nonempty X] : meagerNb X = nbHyperspace X 1 ∩ meagerCompacts X := by
  ext A; rw [mem_meagerNb_iff, mem_inter_iff, mem_nbHyperspace_iff]; exact meager_inter_iff
/-- In a nonempty space $X$, `meagerNbStar X` equals `nbStarHyperspace X 1 ∩ meagerCompacts X`. -/
theorem meagerNbStar_eq [Nonempty X] :
    meagerNbStar X = nbStarHyperspace X 1 ∩ meagerCompacts X := by
  ext A; rw [mem_meagerNbStar_iff, mem_inter_iff, mem_nbStarHyperspace_iff]
  exact meager_inter_iff
/-- In a nonempty space $X$, `meagerShore X` equals `shoreHyperspace X 1 ∩ meagerCompacts X`. -/
theorem meagerShore_eq [Nonempty X] : meagerShore X = shoreHyperspace X 1 ∩ meagerCompacts X := by
  ext A; rw [mem_meagerShore_iff, mem_inter_iff, mem_shoreHyperspace_iff]; exact meager_inter_iff
/-- For any topological space $X$, `meagerNc X` equals `ncHyperspace X 1 ∩ meagerCompacts X`. -/
theorem meagerNc_eq : meagerNc X = ncHyperspace X 1 ∩ meagerCompacts X := by
  ext A; rw [mem_meagerNc_iff, mem_inter_iff, mem_ncHyperspace_iff, Nat.cast_one, and_comm]

/-- Coincidence of the five classical meager degree-$1$ hyperspaces with $H_1(X) \cap M(X)$. -/
theorem definicionesmagras [Nonempty X] :
    meagerNwc X = nwcHyperspace X 1 ∩ meagerCompacts X ∧
    meagerNb X = nbHyperspace X 1 ∩ meagerCompacts X ∧
    meagerNbStar X = nbStarHyperspace X 1 ∩ meagerCompacts X ∧
    meagerShore X = shoreHyperspace X 1 ∩ meagerCompacts X ∧
    meagerNc X = ncHyperspace X 1 ∩ meagerCompacts X :=
  ⟨meagerNwc_eq, meagerNb_eq, meagerNbStar_eq, meagerShore_eq, meagerNc_eq⟩
end SingletonAndMeagerAPI

/-! ### Part 2: Inheritance Under $\mathrm{int}(A) \subseteq C \subseteq A$ -/

section Intaba
variable {X : Type*} [TopologicalSpace X] {n : ℕ} {A C : NonemptyCompacts X}

private lemma sdiff_open_nonempty_of_interior_subset [T2Space X] {V : Set X}
    (h_int : interior (A : Set X) ⊆ (C : Set X)) (hVo : IsOpen V) (hVne : V.Nonempty)
    (hVC : V ⊆ (C : Set X)ᶜ) :
    IsOpen (V \ (A : Set X)) ∧ (V \ (A : Set X)).Nonempty ∧ V \ (A : Set X) ⊆ (A : Set X)ᶜ := by
  refine ⟨hVo.sdiff A.isCompact.isClosed, by_contra fun h_empty ↦ ?_, fun _ hx ↦ hx.2⟩
  obtain ⟨v, hv⟩ := hVne
  exact hVC hv (h_int (interior_maximal (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h_empty))
    hVo hv))
private lemma coe_ne_univ_of_interior_subset (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCu : (C : Set X) ≠ univ) : (A : Set X) ≠ univ := fun hAu ↦
  hCu (eq_univ_of_univ_subset (by simpa [hAu] using h_int))
private lemma intaba_open_hit [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) (F : Set X → Set X)
    (hA : ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ (A : Set X)ᶜ ∧ B.ncard ≤ n ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ (A : Set X)ᶜ →
        ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ (B ∩ F D).Nonempty ∧ (F D ∩ U).Nonempty) :
    ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ (C : Set X)ᶜ ∧ B.ncard ≤ n ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ (C : Set X)ᶜ →
        ∃ D : Set X, IsContinuum D ∧ D ⊆ (C : Set X)ᶜ ∧ (B ∩ F D).Nonempty ∧ (F D ∩ U).Nonempty :=
  let ⟨B, h1, h2, hBA, h3, hB⟩ := hA
  ⟨B, h1, h2, hBA.trans (compl_subset_compl.mpr hCA), h3, fun V hVo hVne hVC ↦
    let ⟨hVAo, hVAne, hVAc⟩ := sdiff_open_nonempty_of_interior_subset h_int hVo hVne hVC
    let ⟨D, hDc, hDA, hBD, hDV⟩ := hB (V \ (A : Set X)) hVAo hVAne hVAc
    ⟨D, hDc, hDA.trans (compl_subset_compl.mpr hCA), hBD,
      hDV.mono (inter_subset_inter_right _ sdiff_subset)⟩⟩

/-- Inheritance of $NBO_n(X)$ under $\mathrm{int}(A) \subseteq C \subseteq A$ in a $T_2$ space. -/
theorem intaba_nbo [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) (hA : A ∈ nboHyperspace X n) : C ∈ nboHyperspace X n := by
  by_cases hCu : (C : Set X) = univ
  · exact mem_nboHyperspace_iff.mpr (Or.inl hCu)
  · exact mem_nboHyperspace_iff.mpr <| Or.inr <|
      (isDegQo_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mpr <|
      intaba_open_hit h_int hCA interior <|
      (isDegQo_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp <|
      (mem_nboHyperspace_iff.mp hA).resolve_left (coe_ne_univ_of_interior_subset h_int hCu)

/-- Inheritance of $NB_n^*(X)$ under $\mathrm{int}(A) \subseteq C \subseteq A$ ($T_2$ space). -/
theorem intaba_nbStar [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) (hA : A ∈ nbStarHyperspace X n) :
    C ∈ nbStarHyperspace X n := by
  by_cases hCu : (C : Set X) = univ
  · exact mem_nbStarHyperspace_iff.mpr (Or.inl hCu)
  · exact mem_nbStarHyperspace_iff.mpr <| Or.inr <|
      (isDegQ4_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mpr <|
      intaba_open_hit h_int hCA id <|
      (isDegQ4_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp <|
      (mem_nbStarHyperspace_iff.mp hA).resolve_left (coe_ne_univ_of_interior_subset h_int hCu)

/-- Inheritance of $S_n(X)$ under $\mathrm{int}(A) \subseteq C \subseteq A$ in a $T_2$ space. -/
theorem intaba_shore [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) (hA : A ∈ shoreHyperspace X n) :
    C ∈ shoreHyperspace X n := by
  by_cases hCu : (C : Set X) = univ
  · exact mem_shoreHyperspace_iff.mpr (Or.inl hCu)
  · obtain ⟨-, hQ5⟩ := (isDegQ5_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp
      ((mem_shoreHyperspace_iff.mp hA).resolve_left (coe_ne_univ_of_interior_subset h_int hCu))
    exact mem_shoreHyperspace_iff.mpr <| Or.inr <|
      (isDegQ5_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mpr
        ⟨nonempty_compl.mpr hCu, fun 𝒰 h𝒰_fin h𝒰 ↦
          let ⟨D, h1, h2, hDA, h3, h4⟩ := hQ5 ((· \ (A : Set X)) '' 𝒰) (h𝒰_fin.image _)
            (by rintro _ ⟨U, hU, rfl⟩; exact sdiff_open_nonempty_of_interior_subset h_int
                  (h𝒰 U hU).1 (h𝒰 U hU).2.1 (h𝒰 U hU).2.2)
          ⟨D, h1, h2, hDA.trans (compl_subset_compl.mpr hCA), h3, fun U hU ↦
            (h4 (U \ (A : Set X)) ⟨U, hU, rfl⟩).mono (inter_subset_inter_right D sdiff_subset)⟩⟩

/-- Inheritance of $NSC_n(X)$ under $\mathrm{int}(A) \subseteq C \subseteq A$ in a $T_2$ space. -/
theorem intaba_nsc [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) (hA : A ∈ nscHyperspace X n) : C ∈ nscHyperspace X n := by
  by_cases hCu : (C : Set X) = univ
  · exact mem_nscHyperspace_iff.mpr (Or.inl hCu)
  · obtain ⟨-, hQ6⟩ := (isDegQ6_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp
      ((mem_nscHyperspace_iff.mp hA).resolve_left (coe_ne_univ_of_interior_subset h_int hCu))
    exact mem_nscHyperspace_iff.mpr <| Or.inr <|
      (isDegQ6_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mpr
        ⟨nonempty_compl.mpr hCu, fun U hU ↦
          let ⟨D, h1, h2, hDA, h3, h4⟩ := hQ6 (fun i ↦ U i \ (A : Set X)) fun i ↦
            sdiff_open_nonempty_of_interior_subset h_int (hU i).1 (hU i).2.1 (hU i).2.2
          ⟨D, h1, h2, hDA.trans (compl_subset_compl.mpr hCA), h3, fun i ↦
            (h4 i).mono (inter_subset_inter_right D sdiff_subset)⟩⟩

/-- Inheritance of $NC_n(X)$ under $\mathrm{int}(A) \subseteq C \subseteq A$. -/
theorem intaba_nc (h_int : interior (A : Set X) ⊆ (C : Set X)) (hCA : (C : Set X) ⊆ (A : Set X))
    (hA : A ∈ ncHyperspace X n) : C ∈ ncHyperspace X n := by
  rw [mem_ncHyperspace_iff] at hA ⊢
  refine (enatCard_connectedComponents_le_of_subset_closure (compl_subset_compl.mpr hCA) ?_).trans
    hA
  rw [closure_compl]; exact compl_subset_compl.mpr h_int

/-- Combined inheritance of $NBO_n, NB_n^*, S_n, NSC_n, NC_n$ when $\mathrm{int}(A) \subseteq C
\subseteq A$ in a Hausdorff space $X$. -/
theorem intaba [T2Space X] (h_int : interior (A : Set X) ⊆ (C : Set X))
    (hCA : (C : Set X) ⊆ (A : Set X)) :
    (A ∈ nboHyperspace X n → C ∈ nboHyperspace X n) ∧
    (A ∈ nbStarHyperspace X n → C ∈ nbStarHyperspace X n) ∧
    (A ∈ shoreHyperspace X n → C ∈ shoreHyperspace X n) ∧
    (A ∈ nscHyperspace X n → C ∈ nscHyperspace X n) ∧
    (A ∈ ncHyperspace X n → C ∈ ncHyperspace X n) :=
  ⟨intaba_nbo h_int hCA, intaba_nbStar h_int hCA, intaba_shore h_int hCA, intaba_nsc h_int hCA,
    intaba_nc h_int hCA⟩
end Intaba

/-! ### Part 3: Finite Open Characterization of $NBO_n(X)$ (`\label{lemanbo}` & Claim L583) -/

section Lemanbo
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuum thickening $\alpha(D) = \bigcup \{K \subseteq Y \mid K\text{ is a continuum and }
K \cap D \neq \emptyset\}$. -/
def continuumThickening (D : Set Y) : Set Y := ⋃₀ {K : Set Y | IsContinuum K ∧ (K ∩ D).Nonempty}
lemma continuumThickening_def (D : Set Y) :
    continuumThickening D = ⋃₀ {K : Set Y | IsContinuum K ∧ (K ∩ D).Nonempty} := by rfl

@[simp, grind =] lemma mem_continuumThickening_iff {D : Set Y} {y : Y} :
    y ∈ continuumThickening D ↔ ∃ K : Set Y, IsContinuum K ∧ (K ∩ D).Nonempty ∧ y ∈ K := by
  rw [continuumThickening_def, mem_sUnion]
  exact ⟨fun ⟨K, ⟨hK, hKD⟩, hyK⟩ ↦ ⟨K, hK, hKD, hyK⟩, fun ⟨K, hK, hKD, hyK⟩ ↦ ⟨K, ⟨hK, hKD⟩, hyK⟩⟩

private lemma isContinuum_union_of_inter {K L : Set Y} (hK : IsContinuum K) (hL : IsContinuum L)
    (hKL : (K ∩ L).Nonempty) : IsContinuum (K ∪ L) :=
  isContinuum_iff.mpr ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hL.isCompact,
    hK.nonempty.mono subset_union_left, hK.isPreconnected.union' hKL hL.isPreconnected⟩
private lemma isContinuum_connectedComponentIn_of_isCompact {D : Set Y} (hD : IsCompact D)
    {x : Y} (hx : x ∈ D) : IsContinuum (connectedComponentIn D x) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  exact isContinuum_iff.mpr ⟨⟨x, mem_connectedComponentIn hx⟩,
    (connectedComponentIn_eq_image hx) ▸
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponentIn_iff.mpr hx⟩
private lemma continuumThickening_mono {D₁ D₂ : Set Y} (h : D₁ ⊆ D₂) :
    continuumThickening D₁ ⊆ continuumThickening D₂ := fun _ hy ↦
  let ⟨K, hK, hKD, hyK⟩ := mem_continuumThickening_iff.mp hy
  mem_continuumThickening_iff.mpr ⟨K, hK, hKD.mono (inter_subset_inter_right K h), hyK⟩
private lemma subset_continuumThickening_self {K : Set Y} (hK : IsContinuum K) :
    K ⊆ continuumThickening K := fun _ hy ↦
  mem_continuumThickening_iff.mpr ⟨K, hK, ⟨_, hy, hy⟩, hy⟩
private lemma subset_continuumThickening_of_inter_nonempty {K₀ D : Set Y} (hK₀ : IsContinuum K₀)
    (h : (continuumThickening K₀ ∩ continuumThickening D).Nonempty) :
    K₀ ⊆ continuumThickening D := by
  obtain ⟨z, hz₀, hzD⟩ := h
  obtain ⟨L₀, hL₀, hL₀K₀, hzL₀⟩ := mem_continuumThickening_iff.mp hz₀
  obtain ⟨L₁, hL₁, hL₁D, hzL₁⟩ := mem_continuumThickening_iff.mp hzD
  exact fun y hy ↦ mem_continuumThickening_iff.mpr ⟨(K₀ ∪ L₀) ∪ L₁, isContinuum_union_of_inter
    (isContinuum_union_of_inter hK₀ hL₀ (by rwa [inter_comm])) hL₁ ⟨z, Or.inr hzL₀, hzL₁⟩,
    hL₁D.mono (inter_subset_inter_left D subset_union_right), Or.inl (Or.inl hy)⟩
private lemma exists_continuum_interior_inter_of_compact_le {D U : Set Y} {n : ℕ}
    (hDc : IsCompact D) (hDn : ENat.card (ConnectedComponents D) ≤ n)
    (hDU : (interior D ∩ U).Nonempty) :
    ∃ K : Set Y, IsContinuum K ∧ (interior K ∩ U).Nonempty := by
  have : Finite (ConnectedComponents D) :=
    ENat.card_lt_top.mp (hDn.trans_lt (WithTop.coe_lt_top n))
  obtain ⟨x, hxD, hxU⟩ := hDU
  exact ⟨connectedComponentIn D x, isContinuum_connectedComponentIn_of_isCompact hDc
    (interior_subset hxD), ⟨x, mem_interior_connectedComponentIn_of_mem_interior_of_finite hxD,
      hxU⟩⟩

/-- Existence of a nonempty compact $D \subseteq Y$ with $\le n$ components, dense $\alpha(D)$,
and nonempty-interior components from finite-open interior hitting. -/
theorem exists_compactsLeComponents_dense_continuumThickening [Nonempty Y] {n : ℕ}
    (h : ∀ 𝒰 : Set (Set Y), 𝒰.Finite → 𝒰.Nonempty → (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) →
      ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧ ENat.card (ConnectedComponents D) ≤ n ∧
        ∀ U ∈ 𝒰, (interior D ∩ U).Nonempty) :
    ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧ ENat.card (ConnectedComponents D) ≤ n ∧
      Dense (continuumThickening D) ∧
      ∀ x ∈ D, (interior (connectedComponentIn D x)).Nonempty := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ Ks : Finset (Set Y), Ks.card = m ∧
    (∀ K ∈ Ks, IsContinuum K ∧ (interior K).Nonempty) ∧
    (Ks : Set (Set Y)).Pairwise (Disjoint on continuumThickening)
  have hP_le : ∀ m, P m → m ≤ n := by
    rintro m ⟨Ks, rfl, hKs, hdisj⟩
    rcases Ks.eq_empty_or_nonempty with rfl | hKs_ne
    · exact Nat.zero_le n
    · obtain ⟨D, -, hDc, hDn, hDhit⟩ := h (interior '' (Ks : Set (Set Y)))
        (Ks.finite_toSet.image _) (hKs_ne.to_set.image _)
        (by rintro _ ⟨K, hK, rfl⟩; exact ⟨isOpen_interior, (hKs K hK).2⟩)
      choose pt hpt using fun K : Ks ↦ hDhit (interior K.1) ⟨K.1, K.2, rfl⟩
      have hinj : Injective (fun K : Ks ↦
          ConnectedComponents.mk (⟨pt K, interior_subset (hpt K).1⟩ : D)) := fun K₁ K₂ hEq ↦ by
        rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at hEq
        have hCc := isContinuum_connectedComponentIn_of_isCompact hDc (interior_subset (hpt K₁).1)
        have hm₁ := mem_connectedComponentIn (interior_subset (hpt K₁).1)
        have h₁ := mem_continuumThickening_iff.mpr
          ⟨_, hCc, ⟨pt K₁, hm₁, interior_subset (hpt K₁).2⟩, hm₁⟩
        have h₂ := mem_continuumThickening_iff.mpr
          ⟨_, hCc, ⟨pt K₂, hEq ▸ mem_connectedComponentIn (interior_subset (hpt K₂).1),
            interior_subset (hpt K₂).2⟩, hm₁⟩
        exact Subtype.ext (by_contra fun hne ↦ disjoint_left.mp (hdisj K₁.2 K₂.2 hne) h₁ h₂)
      simpa [ENat.card_eq_coe_fintype_card] using (ENat.card_le_card_of_injective hinj).trans hDn
  have hP1 : P 1 := by
    obtain ⟨D₀, -, hD₀c, hD₀n, hD₀u⟩ := h {univ} (finite_singleton _) (singleton_nonempty _)
      (by simp [univ_nonempty])
    obtain ⟨K₀, hK₀, hK₀u⟩ := exists_continuum_interior_inter_of_compact_le hD₀c hD₀n
      (hD₀u univ rfl)
    exact ⟨{K₀}, Finset.card_singleton K₀,
      fun _ hK ↦ (Finset.mem_singleton.mp hK) ▸ ⟨hK₀, hK₀u.mono inter_subset_left⟩,
      by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _⟩
  let M : ℕ := Nat.findGreatest P n
  obtain ⟨Ks, hKs_card, hKs, hKs_disj⟩ := Nat.findGreatest_spec (hP_le 1 hP1) hP1
  obtain ⟨K₁, hK₁⟩ := Finset.card_pos.mp (hKs_card ▸ Nat.le_findGreatest (hP_le 1 hP1) hP1)
  let D : Set Y := ⋃ K ∈ Ks, K
  have hsub_D : ∀ {K : Set Y}, K ∈ Ks → K ⊆ D := fun hK ↦ subset_biUnion_of_mem (u := id) hK
  refine ⟨D, (hKs K₁ hK₁).1.nonempty.mono (hsub_D hK₁),
    Ks.finite_toSet.isCompact_biUnion (fun K hK ↦ (hKs K hK).1.isCompact),
    enatCard_connectedComponents_biUnion_finset_le Ks (hKs_card.trans_le (Nat.findGreatest_le n))
      (fun K hK ↦ (hKs K hK).1.isConnected), ?_, fun x hx ↦
        let ⟨K, hK, hxK⟩ := mem_iUnion₂.mp hx
        (hKs K hK).2.mono <| interior_mono <|
          (hKs K hK).1.isPreconnected.subset_connectedComponentIn hxK (hsub_D hK)⟩
  rw [dense_iff_inter_open]; intro W hWo hWne; by_contra h_empty
  have hdisjW : Disjoint W (continuumThickening D) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h_empty)
  obtain ⟨DW, -, hDWc, hDWn, hDWu⟩ := h {W} (finite_singleton _) (singleton_nonempty _)
    (by simp [hWo, hWne])
  obtain ⟨K₀, hK₀, x₀, hx₀K₀, hx₀W⟩ :=
    exists_continuum_interior_inter_of_compact_le hDWc hDWn (hDWu W rfl)
  have hK₀_disj : ∀ K ∈ Ks, Disjoint (continuumThickening K₀) (continuumThickening K) :=
    fun K hK ↦ disjoint_iff_inter_eq_empty.mpr <| by_contra fun hne_inter ↦
      disjoint_left.mp hdisjW hx₀W (((subset_continuumThickening_of_inter_nonempty hK₀
        (nonempty_iff_ne_empty.mpr hne_inter)).trans (continuumThickening_mono (hsub_D hK)))
        (interior_subset hx₀K₀))
  have hK₀_notMem : K₀ ∉ Ks := fun hmem ↦ disjoint_left.mp hdisjW hx₀W
    (continuumThickening_mono (hsub_D hmem)
      (subset_continuumThickening_self hK₀ (interior_subset hx₀K₀)))
  have hP_succ : P (M + 1) := ⟨insert K₀ Ks,
    by rw [Finset.card_insert_of_notMem hK₀_notMem, hKs_card],
    fun K hK ↦ (Finset.mem_insert.mp hK).elim (· ▸ ⟨hK₀, ⟨x₀, hx₀K₀⟩⟩) (hKs K),
    fun A hA B hB hAB ↦ by
      rw [Finset.mem_coe, Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hAB rfl).elim
      · exact hK₀_disj B hB
      · exact (hK₀_disj A hA).symm
      · exact hKs_disj hA hB hAB⟩
  exact Nat.not_succ_le_self M (Nat.le_findGreatest (hP_le (M + 1) hP_succ) hP_succ)

private lemma exists_rep_connectedComponentIn {Z : Type*} [TopologicalSpace Z] {S : Set Z} {n : ℕ}
    (hSne : S.Nonempty) (hSn : ENat.card (ConnectedComponents S) ≤ n) :
    ∃ R : Set S, R.Nonempty ∧ R.Finite ∧ R.ncard ≤ n ∧
      ∀ x ∈ S, ∃ r ∈ R, x ∈ connectedComponentIn S r.1 := by
  classical
  have : Finite (ConnectedComponents S) :=
    ENat.card_lt_top.mp (hSn.trans_lt (WithTop.coe_lt_top n))
  let _ : Fintype (ConnectedComponents S) := Fintype.ofFinite _
  have : Nonempty (ConnectedComponents S) :=
    ConnectedComponents.nonempty_iff_nonempty.mpr hSne.to_subtype
  choose rep hrep using ConnectedComponents.surjective_coe (α := S)
  refine ⟨range rep, range_nonempty rep, finite_range rep, ?_, fun x hx ↦ ?_⟩
  · rw [← image_univ]
    exact (Set.ncard_image_le (toFinite univ)).trans (by
      simpa [ENat.card_eq_coe_fintype_card] using hSn)
  · have hEq := (hrep (ConnectedComponents.mk (⟨x, hx⟩ : S))).symm
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at hEq
    exact ⟨_, mem_range_self _, hEq ▸ mem_connectedComponentIn hx⟩

/-- Finite open family characterization of `IsDegQo Y n` on any topological space $Y$. -/
theorem isDegQo_iff_forall_finite_open {n : ℕ} :
    IsDegQo Y n ↔ Nonempty Y ∧ ∀ 𝒰 : Set (Set Y), 𝒰.Finite → 𝒰.Nonempty →
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
        ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (interior D ∩ U).Nonempty := by
  refine ⟨fun hQ ↦ ⟨hQ.nonempty, fun 𝒰 h𝒰_fin h𝒰_ne h𝒰 ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain ⟨B, -, hB_fin, hB_card, hB⟩ := isDegQo_iff.mp hQ
    choose D hDc hBD hDU using fun U : 𝒰 ↦ hB U.1 (h𝒰 U.1 U.2).1 (h𝒰 U.1 U.2).2
    have : Finite 𝒰 := h𝒰_fin.to_subtype
    obtain ⟨U₀, hU₀⟩ := h𝒰_ne
    refine ⟨⋃ U : 𝒰, D U, (hDc ⟨U₀, hU₀⟩).nonempty.mono (subset_iUnion D ⟨U₀, hU₀⟩),
      isCompact_iUnion fun U ↦ (hDc U).isCompact, ?_, fun U hU ↦
        (hDU ⟨U, hU⟩).mono (inter_subset_inter_left U (interior_mono (subset_iUnion D ⟨U, hU⟩)))⟩
    rw [show (⋃ U : 𝒰, D U) = ⋃ U ∈ (univ : Set 𝒰), D U by simp]
    exact enatCard_connectedComponents_biUnion_le hB_fin hB_card fun U _ ↦
      ⟨(hDc U).isConnected, let ⟨b, hbB, hbi⟩ := hBD U; ⟨b, interior_subset hbi, hbB⟩⟩
  · obtain ⟨D, hDne, hDc, hDn, hdense, hint⟩ :=
      exists_compactsLeComponents_dense_continuumThickening (Y := Y) (n := n) h
    obtain ⟨R, hRne, hRfin, hRcard, hR⟩ := exists_rep_connectedComponentIn hDne hDn
    choose b hb using fun r : D ↦ hint r.1 r.2
    refine isDegQo_iff.mpr ⟨b '' R, hRne.image b, hRfin.image b,
      (Set.ncard_image_le hRfin).trans hRcard, fun U hUo hUne ↦ ?_⟩
    obtain ⟨DF, -, hDFc, hDFn, hDFu⟩ := h {U} (finite_singleton _) (singleton_nonempty _)
      (by simp [hUo, hUne])
    obtain ⟨F, hFc, u₀, hu₀F, hu₀U⟩ :=
      exists_continuum_interior_inter_of_compact_le hDFc hDFn (hDFu U rfl)
    obtain ⟨w, ⟨_, hwF⟩, hwα⟩ := hdense.inter_open_nonempty (U ∩ interior F)
      (hUo.inter isOpen_interior) ⟨u₀, hu₀U, hu₀F⟩
    obtain ⟨K, hKc, ⟨d, hdK, hdD⟩, hwK⟩ := mem_continuumThickening_iff.mp hwα
    obtain ⟨r, hrR, hdE⟩ := hR d hdD
    exact ⟨(connectedComponentIn D r.1 ∪ K) ∪ F, isContinuum_union_of_inter
      (isContinuum_union_of_inter (isContinuum_connectedComponentIn_of_isCompact hDc r.2)
        hKc ⟨d, hdE, hdK⟩) hFc ⟨w, Or.inr hwK, interior_subset hwF⟩,
      ⟨b r, mem_image_of_mem b hrR,
        interior_mono (subset_union_left.trans subset_union_left) (hb r)⟩,
      ⟨u₀, interior_mono subset_union_right hu₀F, hu₀U⟩⟩

/-- Characterization of $A \in NBO_n(X)$ via finite families of nonempty open subsets of
$X \setminus A$ in a Hausdorff space $X$. -/
theorem lemanbo [T2Space X] {A : NonemptyCompacts X} {n : ℕ} :
    A ∈ nboHyperspace X n ↔ ∀ 𝒰 : Set (Set X), 𝒰.Finite → 𝒰.Nonempty →
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty ∧ U ⊆ (A : Set X)ᶜ) →
      ∃ D : Set X, D.Nonempty ∧ IsCompact D ∧ D ⊆ (A : Set X)ᶜ ∧
        ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (interior D ∩ U).Nonempty := by
  have hS : IsOpen (A : Set X)ᶜ := A.isCompact.isClosed.isOpen_compl
  by_cases hAu : (A : Set X) = univ
  · refine ⟨fun _ _ _ ⟨U₀, hU₀⟩ h𝒰 ↦ ?_, fun _ ↦ mem_nboHyperspace_iff.mpr (Or.inl hAu)⟩
    obtain ⟨u, hu⟩ := (h𝒰 U₀ hU₀).2.1; exact ((h𝒰 U₀ hU₀).2.2 hu (hAu ▸ mem_univ u)).elim
  · rw [mem_nboHyperspace_iff, or_iff_right hAu, isDegQo_iff_forall_finite_open]
    refine ⟨fun ⟨_, h⟩ 𝒰 h𝒰_fin h𝒰_ne h𝒰 ↦ ?_,
      fun h ↦ ⟨(nonempty_compl.mpr hAu).to_subtype, fun 𝒰 h𝒰_fin h𝒰_ne h𝒰 ↦ ?_⟩⟩
    · obtain ⟨D, h1, h2, h3, h4⟩ := h ((Subtype.val ⁻¹' ·) '' 𝒰) (h𝒰_fin.image _) (h𝒰_ne.image _)
        (by rintro _ ⟨U, hU, rfl⟩; exact ⟨(h𝒰 U hU).1.preimage continuous_subtype_val,
              let ⟨u, hu⟩ := (h𝒰 U hU).2.1; ⟨⟨u, (h𝒰 U hU).2.2 hu⟩, hu⟩⟩)
      exact ⟨Subtype.val '' D, h1.image _, Topology.IsInducing.subtypeVal.isCompact_iff.mp h2,
        Subtype.coe_image_subset _ D, (enatCard_connectedComponents_image_val D).trans_le h3,
        fun U hU ↦ let ⟨x, hxD, hxU⟩ := h4 (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
          ⟨x.1, (mem_interior_iff_val_mem_interior_image hS).mp hxD, hxU⟩⟩
    · obtain ⟨D, h1, h2, hDA, h3, h4⟩ := h ((Subtype.val '' ·) '' 𝒰) (h𝒰_fin.image _)
        (h𝒰_ne.image _) (by rintro _ ⟨U, hU, rfl⟩; exact ⟨hS.isOpenMap_subtype_val _ (h𝒰 U hU).1,
          (h𝒰 U hU).2.image _, Subtype.coe_image_subset _ U⟩)
      refine ⟨Subtype.val ⁻¹' D, let ⟨d, hd⟩ := h1; ⟨⟨d, hDA hd⟩, hd⟩, ?_,
        (enatCard_connectedComponents_preimage_val hDA).trans_le h3, fun U hU ↦ ?_⟩
      · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
          inter_eq_right.mpr hDA]; exact h2
      · obtain ⟨_, hxD, u, huU, rfl⟩ := h4 (Subtype.val '' U) ⟨U, hU, rfl⟩
        exact ⟨u, (mem_interior_preimage_val_iff hS hDA).mpr hxD, huU⟩

/-- Reformulation of `lemanbo` quantifying directly over `compactsLeComponents X n`. -/
theorem lemanbo_compactsLeComponents [T2Space X] {A : NonemptyCompacts X} {n : ℕ} :
    A ∈ nboHyperspace X n ↔ ∀ 𝒰 : Set (Set X), 𝒰.Finite → 𝒰.Nonempty →
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty ∧ U ⊆ (A : Set X)ᶜ) →
      ∃ K ∈ compactsLeComponents X n, (K : Set X) ⊆ (A : Set X)ᶜ ∧
        ∀ U ∈ 𝒰, (interior (K : Set X) ∩ U).Nonempty := by
  rw [lemanbo]; exact forall₄_congr fun 𝒰 _ _ _ ↦ ⟨fun ⟨D, h1, h2, h3, h4, h5⟩ ↦
      ⟨⟨⟨D, h2⟩, h1⟩, mem_compactsLeComponents_iff.mpr h4, h3, h5⟩,
    fun ⟨K, hK, h3, h5⟩ ↦
      ⟨K, K.nonempty, K.isCompact, h3, mem_compactsLeComponents_iff.mp hK, h5⟩⟩
end Lemanbo

/-! ### Part 4: Open-Shrinking Characterization of $CC_n(X) \setminus \{X\}$ -/

section Lemacc
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Open-neighborhood shrinking characterization of $A \in CC_n(X) \setminus \{X\}$ on a compact
Hausdorff space $X$. -/
theorem lemacc {A : NonemptyCompacts X} {n : ℕ} :
    (A ∈ ccHyperspace X n ∧ (A : Set X) ≠ univ) ↔
      ∀ U : Set X, IsOpen U → (A : Set X) ⊆ U →
        ∃ V : Set X, IsOpen V ∧ (A : Set X) ⊆ V ∧ V ⊆ U ∧
          (Vᶜ : Set X).Nonempty ∧ ENat.card (ConnectedComponents ↥(Vᶜ : Set X)) ≤ n := by
  have hAo : IsOpen (A : Set X)ᶜ := A.isCompact.isClosed.isOpen_compl
  refine ⟨fun ⟨hA, hAu⟩ U hUo hAU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B, hB_ne, hB_fin, hBA, hB_card, hB⟩ :=
      (isDegQ1_subtype_iff_of_isOpen hAo).mp ((mem_ccHyperspace_iff.mp hA).resolve_left hAu)
    by_cases hUu : U = univ
    · subst hUu; obtain ⟨b₀, hb₀B⟩ := hB_ne; obtain ⟨D₀, hD₀c, hD₀A, -, -⟩ := hB b₀ (hBA hb₀B)
      refine ⟨D₀ᶜ, hD₀c.isClosed.isOpen_compl, subset_compl_comm.mp hD₀A, subset_univ _,
        by simpa only [compl_compl] using hD₀c.nonempty, ?_⟩
      rw [compl_compl, enatCard_connectedComponents_eq_one_iff_isConnected.mpr hD₀c.isConnected]
      exact Nat.cast_le.mpr (((Set.ncard_pos hB_fin).mpr ⟨b₀, hb₀B⟩).trans_le hB_card)
    · choose D hDc hDA hyD hBD using fun y : ↥(Uᶜ : Set X) ↦
        hB y.1 (compl_subset_compl.mpr hAU y.2)
      obtain ⟨t, ht_cov⟩ := hUo.isClosed_compl.isCompact.elim_finite_subcover
        (fun y : ↥(Uᶜ : Set X) ↦ interior (D y)) (fun _ ↦ isOpen_interior)
        fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hyD ⟨x, hx⟩⟩
      obtain ⟨x₀, hx₀⟩ := nonempty_compl.mpr hUu
      obtain ⟨y₀, hy₀t, -⟩ := mem_iUnion₂.mp (ht_cov hx₀)
      let E : Set X := ⋃ y ∈ t, D y
      have hE_ne : E.Nonempty := (hDc y₀).nonempty.mono (subset_biUnion_of_mem (u := D) hy₀t)
      refine ⟨Eᶜ, (t.finite_toSet.isClosed_biUnion fun y _ ↦ (hDc y).isClosed).isOpen_compl,
        subset_compl_comm.mp (iUnion₂_subset fun y _ ↦ hDA y),
        compl_subset_comm.mp (ht_cov.trans (iUnion₂_mono fun y _ ↦ interior_subset)),
        by simpa only [compl_compl] using hE_ne, ?_⟩
      rw [compl_compl]
      exact enatCard_connectedComponents_biUnion_le hB_fin hB_card fun y _ ↦
        ⟨(hDc y).isConnected, (hBD y).mono (by rw [inter_comm])⟩
  · obtain ⟨V₀, -, hAV₀, -, hV₀_ne, -⟩ := h univ isOpen_univ (subset_univ _)
    have hAc_ne : ((A : Set X)ᶜ).Nonempty := hV₀_ne.mono (compl_subset_compl.mpr hAV₀)
    have hAu : (A : Set X) ≠ univ := fun hu ↦
      not_nonempty_empty (by rwa [hu, compl_univ] at hAc_ne)
    have hcard : ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n := by
      by_contra hgt
      obtain ⟨W, hWo, hWne, hWd, hWu⟩ :=
        exists_pairwiseDisjoint_isOpen_cover_of_lt_enatCard_connectedComponents hAo
          (not_le.mp hgt)
      choose w hw using hWne
      have hwA : range w ⊆ (A : Set X)ᶜ := by
        rintro _ ⟨i, rfl⟩; exact hWu ▸ mem_iUnion.mpr ⟨i, hw i⟩
      obtain ⟨V, -, hAV, hVU, -, hVn⟩ := h (range w)ᶜ (finite_range w).isClosed.isOpen_compl
        (subset_compl_comm.mp hwA)
      have hle := le_enatCard_connectedComponents_of_pairwiseDisjoint_isOpen
        (U := fun i : Fin (n + 1) ↦ (Subtype.val : ↥(Vᶜ : Set X) → X) ⁻¹' W i)
        (fun i ↦ (hWo i).preimage continuous_subtype_val)
        (fun i ↦ ⟨⟨w i, fun hv ↦ hVU hv (mem_range_self i)⟩, hw i⟩)
        (fun i j hij ↦ (hWd hij).preimage Subtype.val)
        (eq_univ_of_forall fun ⟨z, hz⟩ ↦ by
          have hz' : z ∈ ⋃ i, W i := hWu.symm ▸ compl_subset_compl.mpr hAV hz
          obtain ⟨i, hzi⟩ := mem_iUnion.mp hz'; exact mem_iUnion.mpr ⟨i, hzi⟩)
      exact Nat.not_succ_le_self n (Nat.cast_le.mp (by
        simpa [ENat.card_eq_coe_fintype_card] using hle.trans hVn))
    have hpoint : ∀ z ∈ (A : Set X)ᶜ,
        ∃ E : Set X, IsContinuum E ∧ E ⊆ (A : Set X)ᶜ ∧ z ∈ interior E := fun z hz ↦ by
      obtain ⟨U, Oz, hUo, hOzo, hAU, hzO, hUO⟩ := normal_separation A.isCompact.isClosed
        isClosed_singleton (disjoint_singleton_right.mpr hz)
      obtain ⟨V, hVo, hAV, hVU, -, hVn⟩ := h U hUo hAU
      have : Finite (ConnectedComponents ↥(Vᶜ : Set X)) :=
        ENat.card_lt_top.mp (hVn.trans_lt (WithTop.coe_lt_top n))
      have hz_int : z ∈ interior (Vᶜ : Set X) := interior_maximal
        (hUO.symm.subset_compl_right.trans (compl_subset_compl.mpr hVU)) hOzo (hzO rfl)
      exact ⟨connectedComponentIn (Vᶜ : Set X) z,
        isContinuum_connectedComponentIn_of_isCompact hVo.isClosed_compl.isCompact
          (interior_subset hz_int),
        (connectedComponentIn_subset _ z).trans (compl_subset_compl.mpr hAV),
        mem_interior_connectedComponentIn_of_mem_interior_of_finite hz_int⟩
    choose! E hEc hEA hzE using hpoint
    have hjoin : ∀ a ∈ (A : Set X)ᶜ, ∀ z ∈ connectedComponentIn (A : Set X)ᶜ a,
        ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ a ∈ D ∧ z ∈ interior D := fun a ha ↦ by
      let K : Set X := connectedComponentIn (A : Set X)ᶜ a
      let S : Set X := {z ∈ K |
        ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ a ∈ D ∧ z ∈ interior D}
      have hSo : IsOpen S := isOpen_iff_forall_mem_open.mpr fun z ⟨_, D, hDc, hDA, haD, hzD⟩ ↦
        ⟨interior D, fun w hw ↦ ⟨hDc.isPreconnected.subset_connectedComponentIn haD hDA
          (interior_subset hw), D, hDc, hDA, haD, hw⟩, isOpen_interior, hzD⟩
      have hKSo : IsOpen (K \ S) := isOpen_iff_forall_mem_open.mpr fun z ⟨hzK, hzS⟩ ↦ by
        have hzAc : z ∈ (A : Set X)ᶜ := connectedComponentIn_subset _ a hzK
        have hEK : E z ⊆ K := by
          dsimp only [K]; rw [connectedComponentIn_eq hzK]
          exact (hEc z hzAc).isPreconnected.subset_connectedComponentIn
            (interior_subset (hzE z hzAc)) (hEA z hzAc)
        exact ⟨interior (E z), fun w hw ↦ ⟨hEK (interior_subset hw),
          fun ⟨_, D, hDc, hDA, haD, hwD⟩ ↦ hzS ⟨hzK, D ∪ E z,
            isContinuum_union_of_inter hDc (hEc z hzAc)
              ⟨w, interior_subset hwD, interior_subset hw⟩,
            union_subset hDA (hEA z hzAc), Or.inl haD,
            interior_mono subset_union_right (hzE z hzAc)⟩⟩, isOpen_interior, hzE z hzAc⟩
      have haS : a ∈ S := ⟨mem_connectedComponentIn ha, E a, hEc a ha, hEA a ha,
        interior_subset (hzE a ha), hzE a ha⟩
      have hdisj : K ∩ (S ∩ (K \ S)) = ∅ := by
        rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right, inter_empty]
      have hKS_sub : K ⊆ S :=
        (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn
          S (K \ S) hSo hKSo (fun z hzK ↦ by_cases Or.inl fun hzS ↦ Or.inr ⟨hzK, hzS⟩)
          hdisj).resolve_right fun hsub ↦ (hsub (mem_connectedComponentIn ha)).2 haS
      exact fun z hzK ↦ (hKS_sub hzK).2
    obtain ⟨R, hRne, hRfin, hRcard, hR⟩ := exists_rep_connectedComponentIn hAc_ne hcard
    refine ⟨mem_ccHyperspace_iff.mpr (Or.inr ((isDegQ1_subtype_iff_of_isOpen hAo).mpr
      ⟨Subtype.val '' R, hRne.image _, hRfin.image _, Subtype.coe_image_subset _ R,
        (Set.ncard_image_le hRfin).trans hRcard, fun y hy ↦ ?_⟩)), hAu⟩
    obtain ⟨r, hrR, hy_comp⟩ := hR y hy
    obtain ⟨D, hDc, hDA, hrD, hyD⟩ := hjoin r.1 r.2 y hy_comp
    exact ⟨D, hDc, hDA, hyD, ⟨r.1, mem_image_of_mem _ hrR, hrD⟩⟩

/-- Reformulation of `lemacc` expressing $X \setminus V \in C_n(X)$ via `compactsLeComponents`. -/
theorem lemacc_compactsLeComponents {A : NonemptyCompacts X} {n : ℕ} :
    (A ∈ ccHyperspace X n ∧ (A : Set X) ≠ univ) ↔
      ∀ U : Set X, IsOpen U → (A : Set X) ⊆ U →
        ∃ V : Set X, IsOpen V ∧ (A : Set X) ⊆ V ∧ V ⊆ U ∧
          ∃ K ∈ compactsLeComponents X n, (K : Set X) = Vᶜ := by
  rw [lemacc]; exact forall₃_congr fun U _ _ ↦ exists_congr fun V ↦ and_congr_right fun hVo ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨hne, hcard⟩ ↦ ⟨⟨⟨Vᶜ, hVo.isClosed_compl.isCompact⟩, hne⟩,
          mem_compactsLeComponents_iff.mpr hcard, rfl⟩,
        fun ⟨K, hK, hEq⟩ ↦ ⟨hEq ▸ K.nonempty, hEq ▸ mem_compactsLeComponents_iff.mp hK⟩⟩
end Lemacc

/-! ### Part 5: Inheritance by Unions of Connected Components
Note: in the proof prose of `\label{component}` (parts 2 and 3), the boundary-bumping continuum
$G$ satisfies $D \subsetneq G \subseteq V \subseteq X \setminus C$ (rather than $G \subseteq U$,
since $C \subseteq U$, $D \subseteq V$, and $U \cap V = \emptyset$). -/

section ComponentUnion
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A subset $C$ is a union of connected components of $A$ iff $C \subseteq A$ and $C$ is
component-saturated in $A$. -/
theorem isUnionOfComponents_iff {A C : Set X} :
    (∃ S : Set (Set X), (∀ K ∈ S, ∃ a ∈ A, K = connectedComponentIn A a) ∧ C = ⋃₀ S) ↔
      C ⊆ A ∧ ∀ x ∈ C, connectedComponentIn A x ⊆ C := by
  refine ⟨fun ⟨S, hS, hEq⟩ ↦ ?_, fun ⟨hCA, hsat⟩ ↦ ?_⟩
  · subst hEq; refine ⟨sUnion_subset fun K hK ↦
        let ⟨a, _, hKa⟩ := hS K hK; hKa ▸ connectedComponentIn_subset A a, fun x hx ↦ ?_⟩
    obtain ⟨K, hKS, hxK⟩ := mem_sUnion.mp hx; obtain ⟨a, -, hKa⟩ := hS K hKS
    have hxK' : x ∈ connectedComponentIn A a := hKa ▸ hxK
    rw [← connectedComponentIn_eq hxK', ← hKa]; exact subset_sUnion_of_mem hKS
  · exact ⟨(connectedComponentIn A ·) '' C,
      by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hCA hc, rfl⟩, Subset.antisymm
        (fun c hc ↦ mem_sUnion.mpr ⟨_, mem_image_of_mem _ hc, mem_connectedComponentIn (hCA hc)⟩)
        (sUnion_subset <| by rintro _ ⟨c, hc, rfl⟩; exact hsat c hc)⟩

section ContinuumComponentUnion
variable [CompactSpace X] [ConnectedSpace X] [T2Space X] {A C : NonemptyCompacts X}

omit [CompactSpace X] [T2Space X] in
private lemma coe_eq_univ_of_saturated_of_eq_univ
    (hsat : ∀ x ∈ (C : Set X), connectedComponentIn (A : Set X) x ⊆ (C : Set X))
    (hAu : (A : Set X) = univ) : (C : Set X) = univ := by
  obtain ⟨c₀, hc₀⟩ := C.nonempty; have hsub := hsat c₀ hc₀
  rw [hAu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hsub
  exact eq_univ_of_univ_subset hsub

private lemma exists_continuum_mem_compl_of_sdiff (hCA : (C : Set X) ⊆ (A : Set X))
    (hsat : ∀ y ∈ (C : Set X), connectedComponentIn (A : Set X) y ⊆ (C : Set X))
    {x : X} (hx : x ∈ (A : Set X) \ (C : Set X)) :
    ∃ G : Set X, IsContinuum G ∧ x ∈ G ∧ G ⊆ (C : Set X)ᶜ ∧ (G ∩ (A : Set X)ᶜ).Nonempty := by
  obtain ⟨U, V, _, hVo, hUV, hCU, hDV, -⟩ := exists_disjoint_isOpen_of_isClosed_component
    A.isCompact.isClosed C.isCompact.isClosed hCA hsat hx
  obtain ⟨G, hGc, hDG, hGV, r, hrG, hrA⟩ := exists_isContinuum_ssubset_of_isClosed_of_isOpen
    A.isCompact.isClosed hx.1 hVo hDV fun hVu ↦
      let ⟨c₀, hc₀⟩ := C.nonempty; disjoint_left.mp hUV (hCU hc₀) (hVu ▸ mem_univ c₀)
  exact ⟨G, hGc, hDG.1 (mem_connectedComponentIn hx.1),
    hGV.trans (hUV.symm.subset_compl_right.trans (compl_subset_compl.mpr hCU)), ⟨r, hrG, hrA⟩⟩

/-- Component-union inheritance of $CC_n(X)$ in a compact connected Hausdorff space $X$. -/
theorem component_cc (hCA : (C : Set X) ⊆ (A : Set X))
    (hsat : ∀ x ∈ (C : Set X), connectedComponentIn (A : Set X) x ⊆ (C : Set X))
    (hA : A ∈ ccHyperspace X n) : C ∈ ccHyperspace X n := by
  by_cases hAu : (A : Set X) = univ
  · exact mem_ccHyperspace_iff.mpr (Or.inl (coe_eq_univ_of_saturated_of_eq_univ hsat hAu))
  · obtain ⟨B, h1, h2, hBA, h3, hB⟩ :=
      (isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp
        ((mem_ccHyperspace_iff.mp hA).resolve_left hAu)
    refine mem_ccHyperspace_iff.mpr (Or.inr
      ((isDegQ1_subtype_iff_of_isOpen C.isCompact.isClosed.isOpen_compl).mpr
        ⟨B, h1, h2, hBA.trans (compl_subset_compl.mpr hCA), h3, fun x hxC ↦ ?_⟩))
    by_cases hxA : x ∈ (A : Set X)ᶜ
    · obtain ⟨F, hFc, hFA, hxF, hBF⟩ := hB x hxA
      exact ⟨F, hFc, hFA.trans (compl_subset_compl.mpr hCA), hxF, hBF⟩
    · have hx_sdiff : x ∈ (A : Set X) \ (C : Set X) := ⟨notMem_compl_iff.mp hxA, hxC⟩
      obtain ⟨U, V, hUo, hVo, hUV, hCU, hDV, hAUV⟩ := exists_disjoint_isOpen_of_isClosed_component
        A.isCompact.isClosed C.isCompact.isClosed hCA hsat hx_sdiff
      obtain ⟨W, hWo, hAW, hWUV, -, hWn⟩ := lemacc.mp ⟨hA, hAu⟩ (U ∪ V) (hUo.union hVo) hAUV
      have hUo' : IsOpen (U ∩ W) := hUo.inter hWo
      have hVo' : IsOpen (V ∩ W) := hVo.inter hWo
      have hUV' : Disjoint (U ∩ W) (V ∩ W) := hUV.mono inter_subset_left inter_subset_left
      have hCU' : (C : Set X) ⊆ U ∩ W := subset_inter hCU (hCA.trans hAW)
      have hUW_eq : (U ∩ W) ∪ (V ∩ W) = W := by
        rw [← union_inter_distrib_right, inter_eq_right.mpr hWUV]
      have hUn : ENat.card (ConnectedComponents ↥((U ∩ W)ᶜ : Set X)) ≤ n :=
        (enatCard_connectedComponents_compl_le_of_disjoint_isOpen hUo' hVo' hUV'
          (C.nonempty.mono hCU')).trans (hUW_eq.symm ▸ hWn)
      have : Finite (ConnectedComponents ↥((U ∩ W)ᶜ : Set X)) :=
        ENat.card_lt_top.mp (hUn.trans_lt (WithTop.coe_lt_top n))
      have hx_int : x ∈ interior ((U ∩ W)ᶜ : Set X) :=
        interior_maximal hUV'.symm.subset_compl_right hVo'
          ⟨hDV (mem_connectedComponentIn hx_sdiff.1), hAW hx_sdiff.1⟩
      obtain ⟨r, hrK, hrW⟩ := hUW_eq ▸ nonempty_connectedComponentIn_compl_inter_compl_union
        hUo' hVo' hUV' (C.nonempty.mono hCU') (interior_subset hx_int)
      obtain ⟨F, hFc, hFA, hrF, hBF⟩ := hB r (compl_subset_compl.mpr hAW hrW)
      exact ⟨connectedComponentIn ((U ∩ W)ᶜ : Set X) x ∪ F, isContinuum_union_of_inter
        (isContinuum_connectedComponentIn_of_isCompact hUo'.isClosed_compl.isCompact
          (interior_subset hx_int)) hFc ⟨r, hrK, interior_subset hrF⟩,
        union_subset ((connectedComponentIn_subset _ x).trans (compl_subset_compl.mpr hCU'))
          (hFA.trans (compl_subset_compl.mpr hCA)),
        interior_mono subset_union_left
          (mem_interior_connectedComponentIn_of_mem_interior_of_finite hx_int),
        hBF.mono (inter_subset_inter_right B subset_union_right)⟩

/-- Component-union inheritance of $NWC_n(X)$ in a compact connected Hausdorff space $X$. -/
theorem component_nwc (hCA : (C : Set X) ⊆ (A : Set X))
    (hsat : ∀ x ∈ (C : Set X), connectedComponentIn (A : Set X) x ⊆ (C : Set X))
    (hA : A ∈ nwcHyperspace X n) : C ∈ nwcHyperspace X n := by
  by_cases hAu : (A : Set X) = univ
  · exact mem_nwcHyperspace_iff.mpr (Or.inl (coe_eq_univ_of_saturated_of_eq_univ hsat hAu))
  · obtain ⟨B, h1, h2, hBA, h3, hB⟩ :=
      isDegQ2_subtype_iff.mp ((mem_nwcHyperspace_iff.mp hA).resolve_left hAu)
    refine mem_nwcHyperspace_iff.mpr (Or.inr (isDegQ2_subtype_iff.mpr
      ⟨B, h1, h2, hBA.trans (compl_subset_compl.mpr hCA), h3, fun x hxC ↦ ?_⟩))
    by_cases hxA : x ∈ (A : Set X)ᶜ
    · obtain ⟨F, hFc, hFA, hxF, hBF⟩ := hB x hxA
      exact ⟨F, hFc, hFA.trans (compl_subset_compl.mpr hCA), hxF, hBF⟩
    · obtain ⟨G, hGc, hxG, hGC, r, hrG, hrA⟩ :=
        exists_continuum_mem_compl_of_sdiff hCA hsat ⟨notMem_compl_iff.mp hxA, hxC⟩
      obtain ⟨F, hFc, hFA, hrF, hBF⟩ := hB r hrA
      exact ⟨G ∪ F, isContinuum_union_of_inter hGc hFc ⟨r, hrG, hrF⟩,
        union_subset hGC (hFA.trans (compl_subset_compl.mpr hCA)), Or.inl hxG,
        hBF.mono (inter_subset_inter_right B subset_union_right)⟩

/-- Component-union inheritance of $NC_n(X)$ in a compact connected Hausdorff space $X$. -/
theorem component_nc (hCA : (C : Set X) ⊆ (A : Set X))
    (hsat : ∀ x ∈ (C : Set X), connectedComponentIn (A : Set X) x ⊆ (C : Set X))
    (hA : A ∈ ncHyperspace X n) : C ∈ ncHyperspace X n := by
  rw [mem_ncHyperspace_iff] at hA ⊢
  have hsub : (A : Set X)ᶜ ⊆ (C : Set X)ᶜ := compl_subset_compl.mpr hCA
  have hsurj : Surjective (continuous_inclusion hsub).connectedComponentsMap := fun c ↦ by
    obtain ⟨⟨x, hxC⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    by_cases hxA : x ∈ (A : Set X)ᶜ
    · exact ⟨ConnectedComponents.mk ⟨x, hxA⟩, rfl⟩
    · obtain ⟨G, hGc, hxG, hGC, r, hrG, hrA⟩ :=
        exists_continuum_mem_compl_of_sdiff hCA hsat ⟨notMem_compl_iff.mp hxA, hxC⟩
      refine ⟨ConnectedComponents.mk ⟨r, hrA⟩, ?_⟩
      change ConnectedComponents.mk (⟨r, hsub hrA⟩ : ↥(C : Set X)ᶜ) =
        ConnectedComponents.mk (⟨x, hxC⟩ : ↥(C : Set X)ᶜ)
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hrA) hxC]
      exact connectedComponentIn_eq (hGc.isPreconnected.subset_connectedComponentIn hrG hGC hxG)
  exact (ENat.card_le_card_of_injective (Function.injective_surjInv hsurj)).trans hA

/-- Combined component-union inheritance of $CC_n(X)$, $NWC_n(X)$, and $NC_n(X)$. -/
theorem component (hCA : (C : Set X) ⊆ (A : Set X))
    (hsat : ∀ x ∈ (C : Set X), connectedComponentIn (A : Set X) x ⊆ (C : Set X)) :
    (A ∈ ccHyperspace X n → C ∈ ccHyperspace X n) ∧
    (A ∈ nwcHyperspace X n → C ∈ nwcHyperspace X n) ∧
    (A ∈ ncHyperspace X n → C ∈ ncHyperspace X n) :=
  ⟨component_cc hCA hsat, component_nwc hCA hsat, component_nc hCA hsat⟩

/-- Component-union inheritance phrased directly with $C = \bigcup \mathcal{S}$. -/
theorem component_of_sUnion (hcomp : ∃ S : Set (Set X),
    (∀ K ∈ S, ∃ a ∈ (A : Set X), K = connectedComponentIn (A : Set X) a) ∧ (C : Set X) = ⋃₀ S) :
    (A ∈ ccHyperspace X n → C ∈ ccHyperspace X n) ∧
    (A ∈ nwcHyperspace X n → C ∈ nwcHyperspace X n) ∧
    (A ∈ ncHyperspace X n → C ∈ ncHyperspace X n) :=
  let ⟨hCA, hsat⟩ := isUnionOfComponents_iff.mp hcomp; component hCA hsat
end ContinuumComponentUnion
end ComponentUnion

end Papers.arxiv_2403_15595
