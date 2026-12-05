module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, İsmet Karaca, "$m-$homotopic
   Distances in Digital Images", arXiv:2408.15596, https://arxiv.org/abs/2408.15596. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.15596/README.md.
-/

public import PaperLib.Topology.Digital.Basic
public import PaperLib.Topology.Digital.Homotopy
public import PaperLib.Topology.Digital.HomotopicDistance

/-!
# Digital $m$-Homotopy, $m$-Homotopic Distance, and Related Invariants

Core definitions and foundational API for Melih İs and İsmet Karaca,
*"$m$-homotopic Distances in Digital Images"* (`arXiv:2408.15596`):

1. **Digital $m$-homotopy and $m$-nullhomotopy** (`DigitalMHomotopic`, `DigitalMNullhomotopic`)
   tested against all finite $m$-dimensional digital complexes $(P, c_p) \subseteq \mathbb{Z}^m$
   with $1 \le p \le m$, together with equivalence-relation, whiskering, product, dominance, and
   dimension-antitonicity calculus (`DigitalMHomotopic.anti_dim`).
2. **Higher and binary digital $m$-homotopic distance** (`HasDigitalHigherMDistCover`,
   `digitalHigherMDist`, `HasDigitalMDistCover`, `digitalMDist`), adjacent-chain characterization
   (`hasDigitalHigherMDistCover_iff_chain`), and two-map specialization (`digitalHigherMDist_pair`).
3. **Digital $m$-Lusternik–Schnirelmann category** of digital maps and digital images
   (`HasDigitalMapMCatCover`, `digitalMapMCat`, `digitalMCat`).
4. **Digital $m$-topological complexity** of digital maps and digital images via path-space
   motion-planning sections (`HasDigitalMapMTCSectionOn`, `HasDigitalMapMTCCover`, `digitalMapMTC`,
   `digitalMTC`), the literal universal-section predicate (`HasLiteralUnivMTCSectionOn`), higher
   digital $m$-topological complexity (`digitalHigherMTC`), and domain-product map $m$-complexity
   (`digitalDomHigherMapMTC`, `digitalDomMapMTC`).
5. **Bundled digital $m$-homotopy equivalences and digital fiber $m$-homotopy equivalences**
   (`DigitalMHomotopyEquiv`, `DigitalFiberMHomotopyEquiv`).

## Main declarations

- **Digital $m$-homotopy & $m$-nullhomotopy**: `DigitalMHomotopic`,
  `digitalMHomotopic_of_digitalHomotopic`, `DigitalMHomotopic.refl`, `DigitalMHomotopic.symm`,
  `DigitalMHomotopic.trans`, `DigitalMHomotopic.comp_left`, `DigitalMHomotopic.comp_right`,
  `DigitalMHomotopic.restrict`, `DigitalMHomotopic.piMk`, `DigitalMHomotopic.piMap`,
  `DigitalMHomotopic.of_digitalDominates_right`, `DigitalMHomotopic.of_digitalDominates_left`,
  `DigitalMHomotopic.anti_dim`, `DigitalMNullhomotopic`,
  `digitalMNullhomotopic_of_digitalNullhomotopic`, `DigitalMNullhomotopic.comp_left`,
  `DigitalMNullhomotopic.comp_right`, `digitalMNullhomotopic_iff_digitalMHomotopic_const`.
- **Higher & binary digital $m$-homotopic distance**: `HasDigitalHigherMDistCover`,
  `HasDigitalHigherMDistCover.mono`, `digitalMHomotopic_forall_iff_chain`,
  `hasDigitalHigherMDistCover_iff_chain`, `digitalHigherMDist`,
  `digitalHigherMDist_le_coe_iff`, `le_digitalHigherMDist_iff`, `digitalHigherMDist_comp_iso`,
  `HasDigitalMDistCover`, `HasDigitalMDistCover.mono`,
  `hasDigitalHigherMDistCover_pair_iff`, `digitalMDist`, `digitalMDist_le_coe_iff`,
  `le_digitalMDist_iff`, `digitalHigherMDist_pair`.
- **Digital $m$-category**: `HasDigitalMapMCatCover`, `HasDigitalMapMCatCover.mono`,
  `digitalMapMCat`, `digitalMapMCat_le_coe_iff`, `le_digitalMapMCat_iff`,
  `digitalMCat`, `digitalMCat_le_coe_iff`, `le_digitalMCat_iff`, `digitalMapMCat_id`.
- **Digital $m$-topological complexity**: `HasDigitalMapMTCSectionOn`,
  `HasLiteralUnivMTCSectionOn`, `HasDigitalMapMTCCover`,
  `HasDigitalMapMTCCover.mono`, `digitalMapMTC`, `digitalMapMTC_le_coe_iff`,
  `le_digitalMapMTC_iff`, `digitalMTC`, `digitalMTC_le_coe_iff`, `le_digitalMTC_iff`,
  `digitalMapMTC_id`, `digitalHigherMTC`, `digitalHigherMTC_one`,
  `digitalHigherMTC_of_ne_one`, `digitalDomHigherMapMTC`,
  `digitalDomMapMTC`, `digitalDomHigherMapMTC_two`, `digitalHigherMTC_two`.
- **Digital $m$-homotopy & fiber $m$-homotopy equivalences**: `DigitalMHomotopyEquiv`,
  `DigitalMHomotopyEquiv.refl`, `DigitalMHomotopyEquiv.symm`, `DigitalMHomotopyEquiv.trans`,
  `DigitalMHomotopyEquiv.piCongr`, `toDigitalMHomotopyEquiv`,
  `DigitalFiberMHomotopyEquiv`, `DigitalFiberMHomotopyEquiv.toDigitalMHomotopyEquiv`,
  `DigitalFiberMHomotopyEquiv.refl`, `DigitalFiberMHomotopyEquiv.symm`,
  `DigitalFiberMHomotopyEquiv.trans`, `toDigitalFiberMHomotopyEquiv`.

## Source correspondence

`main.tex` (`arXiv:2408.15596`):
- `\label{sec:1}` (Section 2): `DigitalMHomotopic`, `DigitalMNullhomotopic`,
  `DigitalMHomotopic.anti_dim`, `digitalMNullhomotopic_iff_digitalMHomotopic_const`.
- `\label{subsec:1}`, `\label{def1}` (Section 3.1): `HasDigitalMDistCover`, `digitalMDist`.
- `\label{subsec:2}`, `\label{def2}`, `\label{def5}` (Section 3.2): `HasDigitalMapMCatCover`,
  `digitalMapMCat`, `digitalMCat`, `digitalMapMCat_id`.
- `\label{subsec:2}`, `\label{def3}`, `\label{def6}` (Section 3.2): `HasDigitalMapMTCSectionOn`,
  `HasLiteralUnivMTCSectionOn`, `HasDigitalMapMTCCover`, `digitalMapMTC`, `digitalMTC`,
  `digitalMapMTC_id`, `digitalDomMapMTC`.
- `\label{subsec:3}`, `\label{def4}` (Section 4.1): `HasDigitalHigherMDistCover`,
  `hasDigitalHigherMDistCover_iff_chain`, `digitalHigherMDist`, `digitalHigherMDist_pair`.
- `\label{subsec:4}` (Section 4.2): `digitalHigherMTC`, `digitalHigherMTC_one`,
  `digitalDomHigherMapMTC`, `digitalDomHigherMapMTC_two`, `DigitalMHomotopyEquiv`,
  `DigitalFiberMHomotopyEquiv`, `toDigitalFiberMHomotopyEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15596

open SimpleGraph SimpleGraph.Digital PaperLib.SimpleGraph.Digital

/-! ### 1. Private Lattice and Zero-Padding Helpers -/

section PrivateHelpers

private lemma exists_fin_cover_mono {α : Type*} (Q : Set α → Prop) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (h : ∃ X : Fin (q₁ + 1) → Set α, (⋃ j, X j) = Set.univ ∧ ∀ j, Q (X j)) :
    ∃ X : Fin (q₂ + 1) → Set α, (⋃ j, X j) = Set.univ ∧ ∀ j, Q (X j) := by
  rcases h with ⟨X, huniv, hQ⟩
  refine ⟨fun j ↦ if hj : j.1 < q₁ + 1 then X ⟨j.1, hj⟩ else X 0,
    Set.eq_univ_iff_forall.mpr fun a ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, haj⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ a)
    exact Set.mem_iUnion.mpr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hq)⟩,
      by simp [j.2, haj]⟩
  · by_cases hj : j.1 < q₁ + 1
    · simp only [hj, ↓reduceDIte]; exact hQ ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]; exact hQ 0

private lemma sInf_natCast_le_coe_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃q₁ q₂ : ℕ⦄, q₁ ≤ q₂ → P q₁ → P q₂) {q : ℕ} :
    sInf ((fun r : ℕ ↦ (r : ℕ∞)) '' { r : ℕ | P r }) ≤ (q : ℕ∞) ↔ P q := by
  refine ⟨fun hle ↦ ?_, fun hP ↦ sInf_le ⟨q, hP, rfl⟩⟩
  by_contra hnotP
  have hlb : ((q + 1 : ℕ) : ℕ∞) ≤ sInf ((fun r : ℕ ↦ (r : ℕ∞)) '' { r : ℕ | P r }) := by
    refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    have hgt : q + 1 ≤ r := by
      by_contra! hlt; exact hnotP (hmono (Nat.le_of_lt_succ hlt) hr)
    exact Nat.cast_le.mpr hgt
  have hbad : q + 1 ≤ q := Nat.cast_le.mp (hlb.trans hle)
  omega

private lemma le_sInf_natCast_iff {P : ℕ → Prop} {x : ℕ∞} :
    x ≤ sInf ((fun r : ℕ ↦ (r : ℕ∞)) '' { r : ℕ | P r }) ↔ ∀ q : ℕ, P q → x ≤ (q : ℕ∞) := by
  rw [le_sInf_iff, Set.forall_mem_image]; rfl

private def zeroPadIntVec {m₁ m₂ : ℕ} (x : Fin m₁ → ℤ) (j : Fin m₂) : ℤ :=
  if hj : j.1 < m₁ then x ⟨j.1, hj⟩ else 0

private def truncIntVec {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (y : Fin m₂ → ℤ) (i : Fin m₁) : ℤ :=
  y (Fin.castLE hm i)

private lemma truncIntVec_zeroPadIntVec {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (x : Fin m₁ → ℤ) :
    truncIntVec hm (zeroPadIntVec (m₂ := m₂) x) = x := by
  ext i; simp [truncIntVec, zeroPadIntVec, i.2]

private lemma zeroPadIntVec_injective {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Function.Injective (zeroPadIntVec (m₁ := m₁) (m₂ := m₂)) :=
  Function.LeftInverse.injective (truncIntVec_zeroPadIntVec hm)

private lemma kongAdj_zeroPadIntVec_iff {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (p : ℕ)
    (x y : Fin m₁ → ℤ) :
    (digitalGridGraph m₂ p).Adj (zeroPadIntVec (m₂ := m₂) x) (zeroPadIntVec (m₂ := m₂) y) ↔
      (digitalGridGraph m₁ p).Adj x y := by
  rw [digitalGridGraph_adj_iff_card, digitalGridGraph_adj_iff_card,
    (zeroPadIntVec_injective hm).ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have hle_iff : (∀ j : Fin m₂, (zeroPadIntVec x j - zeroPadIntVec y j).natAbs ≤ 1) ↔
      ∀ i : Fin m₁, (x i - y i).natAbs ≤ 1 := by
    refine ⟨fun hj i ↦ by simpa [zeroPadIntVec, i.2] using hj (Fin.castLE hm i), fun hi j ↦ ?_⟩
    by_cases hj : j.1 < m₁
    · simpa [zeroPadIntVec, hj] using hi ⟨j.1, hj⟩
    · simp [zeroPadIntVec, hj]
  have hfilt :
      (Finset.univ.filter fun j : Fin m₂ ↦ (zeroPadIntVec x j - zeroPadIntVec y j).natAbs = 1) =
        (Finset.univ.filter fun i : Fin m₁ ↦ (x i - y i).natAbs = 1).map (Fin.castLEEmb hm) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    refine ⟨fun hj1 ↦ ?_, ?_⟩
    · by_cases hj : j.1 < m₁
      · exact ⟨⟨j.1, hj⟩, by simpa [zeroPadIntVec, hj] using hj1, rfl⟩
      · simp [zeroPadIntVec, hj] at hj1
    · rintro ⟨i, hi1, rfl⟩; simpa [zeroPadIntVec, i.2] using hi1
  rw [hle_iff, hfilt, Finset.card_map]

private def kongAdjZeroPadInduceIso {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (p : ℕ)
    (P : Finset (Fin m₁ → ℤ)) :
    (digitalGridGraph m₁ p).induce (P : Set (Fin m₁ → ℤ)) ≃g
      (digitalGridGraph m₂ p).induce
        ((P.map ⟨zeroPadIntVec, zeroPadIntVec_injective hm⟩ : Finset (Fin m₂ → ℤ)) :
          Set (Fin m₂ → ℤ)) where
  toEquiv :=
    { toFun := fun u ↦ ⟨zeroPadIntVec u.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩)⟩
      invFun := fun v ↦ ⟨truncIntVec hm v.1, by
        obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.2)
        change truncIntVec hm v.1 ∈ P; rw [← hxv]
        change truncIntVec hm (zeroPadIntVec x) ∈ P; rwa [truncIntVec_zeroPadIntVec hm]⟩
      left_inv := fun u ↦ Subtype.ext (truncIntVec_zeroPadIntVec hm u.1)
      right_inv := fun v ↦ Subtype.ext <| by
        obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.2)
        change zeroPadIntVec (truncIntVec hm v.1) = v.1; rw [← hxv]
        change zeroPadIntVec (truncIntVec hm (zeroPadIntVec x)) = zeroPadIntVec x
        rw [truncIntVec_zeroPadIntVec hm] }
  map_rel_iff' {u₁ u₂} := by
    rw [induce_adj, induce_adj]; exact kongAdj_zeroPadIntVec_iff hm p u₁.1 u₂.1

end PrivateHelpers

/-! ### 2. Digital $m$-Homotopy and Digital $m$-Nullhomotopy -/

section DigitalMHomotopyDefs

/-- Two maps `h, k : A → B` are digitally $(\kappa, \mu)$-$m$-homotopic if for every finite subset
`P : Finset (Fin m → ℤ)`, every Kong parameter `1 ≤ p ≤ m`, and every digitally continuous probe
`φ : P → A` out of `(digitalGridGraph m p).induce P`, `h ∘ φ` and `k ∘ φ` are digitally homotopic
in `μ`. -/
def DigitalMHomotopic (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : Prop :=
  ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m →
    ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
      DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
      DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ (h ∘ φ) (k ∘ φ)

theorem digitalMHomotopic_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : DigitalMHomotopic m κ μ h k =
      (∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m
          → ℤ))) μ (h ∘ φ) (k ∘ φ)) := rfl
@[simp, grind =] theorem digitalMHomotopic_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} : DigitalMHomotopic m κ μ h k ↔
      ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ (h ∘ φ) (k ∘ φ) :=
          Iff.rfl

/-- A map `h : A → B` is digitally $(\kappa, \mu)$-$m$-nullhomotopic if for every finite subset
`P : Finset (Fin m → ℤ)`, every Kong parameter `1 ≤ p ≤ m`, and every digitally continuous probe
`φ : P → A` out of `(digitalGridGraph m p).induce P`, `h ∘ φ` is digitally nullhomotopic in `μ`. -/
def DigitalMNullhomotopic (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : Prop :=
  ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m →
    ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
      DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
      DigitalNullhomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ (h ∘ φ)

theorem digitalMNullhomotopic_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : DigitalMNullhomotopic m κ μ h =
      (∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
        DigitalNullhomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ (h ∘ φ)) := rfl
@[simp, grind =] theorem digitalMNullhomotopic_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} : DigitalMNullhomotopic m κ μ h ↔
      ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → A,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) κ φ →
        DigitalNullhomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ (h ∘ φ) :=
          Iff.rfl

end DigitalMHomotopyDefs

section DigitalMHomotopyCalculus

variable {m : ℕ} {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C}

/-- Every digital $(\kappa, \mu)$-homotopy induces a digital $(\kappa, \mu)$-$m$-homotopy. -/
theorem digitalMHomotopic_of_digitalHomotopic {h k : A → B} (H : DigitalHomotopic κ μ h k) :
    DigitalMHomotopic m κ μ h k := fun _ _ _ _ _ hφ ↦ H.comp_right hφ

/-- Reflexivity of `DigitalMHomotopic` on digitally $(\kappa, \mu)$-continuous maps. -/
theorem DigitalMHomotopic.refl {h : A → B} (hh : DigitalContinuous κ μ h) :
    DigitalMHomotopic m κ μ h h := digitalMHomotopic_of_digitalHomotopic (DigitalHomotopic.refl hh)

/-- Symmetry of `DigitalMHomotopic`. -/
theorem DigitalMHomotopic.symm {h k : A → B} (H : DigitalMHomotopic m κ μ h k) :
    DigitalMHomotopic m κ μ k h := fun P p hp1 hpm φ hφ ↦ (H P p hp1 hpm φ hφ).symm

/-- Transitivity of `DigitalMHomotopic`. -/
theorem DigitalMHomotopic.trans {f g h : A → B} (H₁ : DigitalMHomotopic m κ μ f g)
    (H₂ : DigitalMHomotopic m κ μ g h) : DigitalMHomotopic m κ μ f h :=
  fun P p hp1 hpm φ hφ ↦ (H₁ P p hp1 hpm φ hφ).trans (H₂ P p hp1 hpm φ hφ)

/-- Left whiskering: post-composition with a digitally continuous map preserves
`DigitalMHomotopic`. -/
theorem DigitalMHomotopic.comp_left {α : B → C} {h k : A → B} (hα : DigitalContinuous μ ν α)
    (H : DigitalMHomotopic m κ μ h k) : DigitalMHomotopic m κ ν (α ∘ h) (α ∘ k) :=
  fun P p hp1 hpm φ hφ ↦ DigitalHomotopic.comp_left hα (H P p hp1 hpm φ hφ)

/-- Right whiskering: pre-composition with a digitally continuous map preserves
`DigitalMHomotopic`. -/
theorem DigitalMHomotopic.comp_right {h k : A → B} {β : C → A} (H : DigitalMHomotopic m κ μ h k)
    (hβ : DigitalContinuous ν κ β) : DigitalMHomotopic m ν μ (h ∘ β) (k ∘ β) :=
  fun P p hp1 hpm φ hφ ↦ H P p hp1 hpm (β ∘ φ) (hβ.comp hφ)

/-- Restriction of `DigitalMHomotopic m κ μ h k` to an induced subimage `κ.induce S`. -/
theorem DigitalMHomotopic.restrict {h k : A → B} (H : DigitalMHomotopic m κ μ h k) (S : Set A) :
    DigitalMHomotopic m (κ.induce S) μ (fun x : S ↦ h x.1) (fun x : S ↦ k x.1) :=
  H.comp_right (digitalContinuous_subtypeVal κ S)

/-- Indexed tuple digital $m$-homotopy into `strongPi G` over a finite index type `ι`. -/
theorem DigitalMHomotopic.piMk {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : (i : ι) → SimpleGraph (V i)} {f g : (i : ι) → A → V i}
    (H : ∀ i, DigitalMHomotopic m κ (G i) (f i) (g i)) :
    DigitalMHomotopic m κ (strongPi G) (fun a i ↦ f i a) (fun a i ↦ g i a) :=
  fun P p hp1 hpm φ hφ ↦ DigitalHomotopic.piMk fun i ↦ H i P p hp1 hpm φ hφ

/-- Coordinatewise digital $m$-homotopy between indexed strong products over a finite index type. -/
theorem DigitalMHomotopic.piMap {ι : Type*} [Finite ι] {V₁ V₂ : ι → Type*}
    {G₁ : (i : ι) → SimpleGraph (V₁ i)} {G₂ : (i : ι) → SimpleGraph (V₂ i)}
    {f g : (i : ι) → V₁ i → V₂ i} (H : ∀ i, DigitalMHomotopic m (G₁ i) (G₂ i) (f i) (g i)) :
    DigitalMHomotopic m (strongPi G₁) (strongPi G₂)
      (fun x i ↦ f i (x i)) (fun x i ↦ g i (x i)) :=
  DigitalMHomotopic.piMk fun i ↦ (H i).comp_right
    (digitalContinuous_piEval G₁ i)

/-- Post-weakening of codomain adjacency in `DigitalMHomotopic` under `DigitalDominates μ₁ μ₂`. -/
theorem DigitalMHomotopic.of_digitalDominates_right {μ₁ μ₂ : SimpleGraph B} {h k : A → B}
    (H : DigitalMHomotopic m κ μ₁ h k) (hdom : DigitalDominates μ₁ μ₂) :
    DigitalMHomotopic m κ μ₂ h k :=
  fun P p hp1 hpm φ hφ ↦ (H P p hp1 hpm φ hφ).of_digitalDominates_right hdom

/-- Pre-strengthening of domain adjacency in `DigitalMHomotopic` under `DigitalDominates κ₂ κ₁`. -/
theorem DigitalMHomotopic.of_digitalDominates_left {κ₁ κ₂ : SimpleGraph A} {h k : A → B}
    (H : DigitalMHomotopic m κ₁ μ h k) (hdom : DigitalDominates κ₂ κ₁) :
    DigitalMHomotopic m κ₂ μ h k :=
  H.comp_right (digitalContinuous_of_digitalDominates_left hdom (digitalContinuous_id κ₁))

/-- **Dimension antitonicity of digital $m$-homotopy**: if `m₁ ≤ m₂`, every digital
$m_2$-homotopy restricts via zero-padding $\mathbb{Z}^{m_1} \hookrightarrow \mathbb{Z}^{m_2}$ to a
digital $m_1$-homotopy. -/
theorem DigitalMHomotopic.anti_dim {m₁ m₂ : ℕ} {h k : A → B} (hm : m₁ ≤ m₂)
    (H : DigitalMHomotopic m₂ κ μ h k) : DigitalMHomotopic m₁ κ μ h k := by
  intro P p hp1 hpm₁ φ hφ
  let e := kongAdjZeroPadInduceIso hm p P
  have hcomp := (H (P.map ⟨zeroPadIntVec, zeroPadIntVec_injective hm⟩) p hp1 (hpm₁.trans hm)
    (φ ∘ e.symm) (hφ.comp (Iso.digitalContinuous_symm e))).comp_right (Iso.digitalContinuous e)
  have heq₁ : (h ∘ (φ ∘ e.symm)) ∘ e = h ∘ φ :=
    funext fun u ↦ congrArg h (congrArg φ (e.symm_apply_apply u))
  have heq₂ : (k ∘ (φ ∘ e.symm)) ∘ e = k ∘ φ :=
    funext fun u ↦ congrArg k (congrArg φ (e.symm_apply_apply u))
  rwa [heq₁, heq₂] at hcomp

/-- Every digitally $(\kappa, \mu)$-nullhomotopic map is digitally
$(\kappa, \mu)$-$m$-nullhomotopic. -/
theorem digitalMNullhomotopic_of_digitalNullhomotopic {h : A → B}
    (H : DigitalNullhomotopic κ μ h) :
    DigitalMNullhomotopic m κ μ h := fun _ _ _ _ _ hφ ↦ H.comp_right hφ

/-- Post-composition with a digitally continuous map preserves `DigitalMNullhomotopic`. -/
theorem DigitalMNullhomotopic.comp_left {α : B → C} {h : A → B} (hα : DigitalContinuous μ ν α)
    (H : DigitalMNullhomotopic m κ μ h) : DigitalMNullhomotopic m κ ν (α ∘ h) :=
  fun P p hp1 hpm φ hφ ↦ DigitalNullhomotopic.comp_left (h := h ∘ φ) hα (H P p hp1 hpm φ hφ)

/-- Pre-composition with a digitally continuous map preserves `DigitalMNullhomotopic`. -/
theorem DigitalMNullhomotopic.comp_right {h : A → B} {β : C → A}
    (H : DigitalMNullhomotopic m κ μ h) (hβ : DigitalContinuous ν κ β) :
    DigitalMNullhomotopic m ν μ (h ∘ β) :=
  fun P p hp1 hpm φ hφ ↦ H P p hp1 hpm (β ∘ φ) (hβ.comp hφ)

/-- Into a preconnected target graph `μ`, `DigitalMNullhomotopic m κ μ h` is equivalent to being
digitally $m$-homotopic to `Function.const A c` for any basepoint `c : B`. -/
theorem digitalMNullhomotopic_iff_digitalMHomotopic_const {h : A → B} (hconn : μ.Preconnected)
    (c : B) : DigitalMNullhomotopic m κ μ h ↔ DigitalMHomotopic m κ μ h (Function.const A c) := by
  refine ⟨fun H P p hp1 hpm φ hφ ↦ ?_, fun H P p hp1 hpm φ hφ ↦ ⟨c, H P p hp1 hpm φ hφ⟩⟩
  obtain ⟨c', hc'⟩ := H P p hp1 hpm φ hφ
  exact hc'.trans (digitalHomotopic_const_of_preconnected hconn)

end DigitalMHomotopyCalculus

/-! ### 3. Higher and Binary Digital $m$-Homotopic Distance -/

section DigitalMHomotopicDistance

/-- Existence of a `(q + 1)`-subset cover `X₀, …, X_q` of `A` on each piece of which all maps in
`h : Fin n → A → B` are pairwise digitally $m$-homotopic. -/
def HasDigitalHigherMDistCover (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
    ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
      DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h i₁ x.1) (fun x ↦ h i₂ x.1)

theorem hasDigitalHigherMDistCover_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) {n : ℕ} (h : Fin n → A → B) (q : ℕ) :
    HasDigitalHigherMDistCover m κ μ h q =
      (∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧ ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
        DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h i₁ x.1) (fun x ↦ h i₂ x.1)) := rfl
@[simp, grind =] theorem hasDigitalHigherMDistCover_iff {m : ℕ} {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} {q : ℕ} :
    HasDigitalHigherMDistCover m κ μ h q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧ ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
        DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h i₁ x.1) (fun x ↦ h i₂ x.1) := Iff.rfl

/-- Upward monotonicity of `HasDigitalHigherMDistCover` in the cover index `q`. -/
theorem HasDigitalHigherMDistCover.mono {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (H : HasDigitalHigherMDistCover m κ μ h q₁) : HasDigitalHigherMDistCover m κ μ h q₂ :=
  exists_fin_cover_mono (fun U ↦ ∀ i₁ i₂ : Fin n,
    DigitalMHomotopic m (κ.induce U) μ (fun x ↦ h i₁ x.1) (fun x ↦ h i₂ x.1)) hq H

private lemma digitalMHomotopic_chain_steps {m n : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i))
    (hchain : ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalMHomotopic m κ μ (h i) (h ⟨i.1 + 1, hi⟩)) :
    ∀ (d k : ℕ) (hk : k + d < n), DigitalMHomotopic m κ μ (h ⟨k, by omega⟩) (h ⟨k + d, hk⟩)
  | 0, k, hk => DigitalMHomotopic.refl (hh ⟨k, hk⟩)
  | d + 1, k, hk =>
    (digitalMHomotopic_chain_steps hh hchain d k (by omega)).trans
      (hchain ⟨k + d, by omega⟩ hk)

/-- For digitally $(\kappa, \mu)$-continuous maps `h : Fin n → A → B`, pairwise digital
$m$-homotopy across all `i₁, i₂ : Fin n` is equivalent to adjacent-step digital $m$-homotopy
`h i ≃_m h (i + 1)` for `i + 1 < n`. -/
theorem digitalMHomotopic_forall_iff_chain {m n : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i)) :
    (∀ i₁ i₂ : Fin n, DigitalMHomotopic m κ μ (h i₁) (h i₂)) ↔
      ∀ (i : Fin n) (hi : i.1 + 1 < n), DigitalMHomotopic m κ μ (h i) (h ⟨i.1 + 1, hi⟩) := by
  refine ⟨fun hall i hi ↦ hall i ⟨i.1 + 1, hi⟩, fun hchain i₁ i₂ ↦ ?_⟩
  rcases le_total i₁.1 i₂.1 with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hk : i₁.1 + d < n := hd ▸ i₂.2
    have hstep := digitalMHomotopic_chain_steps hh hchain d i₁.1 hk
    have hi₂ : (⟨i₁.1 + d, hk⟩ : Fin n) = i₂ := Fin.ext hd.symm
    rwa [hi₂] at hstep
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hk : i₂.1 + d < n := hd ▸ i₁.2
    have hstep := (digitalMHomotopic_chain_steps hh hchain d i₂.1 hk).symm
    have hi₁ : (⟨i₂.1 + d, hk⟩ : Fin n) = i₁ := Fin.ext hd.symm
    rwa [hi₁] at hstep

/-- **Adjacent-chain characterization of `HasDigitalHigherMDistCover`**: for digitally continuous
maps `h : Fin n → A → B`, pairwise digital $m$-homotopy on each piece `X j` is equivalent to the
chain condition `h₁ ∘ φ ≃ … ≃ h_n ∘ φ`. -/
theorem hasDigitalHigherMDistCover_iff_chain {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} (hh : ∀ i, DigitalContinuous κ μ (h i))
    {q : ℕ} : HasDigitalHigherMDistCover m κ μ h q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ (j : Fin (q + 1)) (i : Fin n) (hi : i.1 + 1 < n),
          DigitalMHomotopic m (κ.induce (X j)) μ
            (fun x ↦ h i x.1) (fun x ↦ h ⟨i.1 + 1, hi⟩ x.1) := by
  rw [hasDigitalHigherMDistCover_iff]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  exact digitalMHomotopic_forall_iff_chain (h := fun i (x : X j) ↦ h i x.1)
    (fun i ↦ (hh i).restrict (X j))

/-- The **digital higher $m$-homotopic distance** $\mathrm{D}_m(h_1, \dots, h_n; \kappa, \mu)$ in
`ℕ∞`: the infimum of `(q : ℕ∞)` over all `q : ℕ` admitting a `(q + 1)`-subset pairwise
digital-$m$-homotopy cover (`⊤` if no finite cover exists). -/
noncomputable def digitalHigherMDist (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHigherMDistCover m κ μ h q })

theorem digitalHigherMDist_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) : digitalHigherMDist m κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHigherMDistCover m κ μ h q }) := rfl

/-- `digitalHigherMDist m κ μ h ≤ (q : ℕ∞)` iff `HasDigitalHigherMDistCover m κ μ h q`. -/
theorem digitalHigherMDist_le_coe_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} {q : ℕ} :
    digitalHigherMDist m κ μ h ≤ (q : ℕ∞) ↔ HasDigitalHigherMDistCover m κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ hq ↦ HasDigitalHigherMDistCover.mono hq

/-- Lower bound characterization `x ≤ digitalHigherMDist m κ μ h` against all finite covers. -/
theorem le_digitalHigherMDist_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} {x : ℕ∞} :
    x ≤ digitalHigherMDist m κ μ h ↔
      ∀ q : ℕ, HasDigitalHigherMDistCover m κ μ h q → x ≤ (q : ℕ∞) := le_sInf_natCast_iff

private lemma hasDigitalHigherMDistCover_of_iso_comp {m : ℕ} {A₁ A₂ B : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {μ : SimpleGraph B} (e : κ₁ ≃g κ₂)
    {n : ℕ} {g : Fin n → A₂ → B} {q : ℕ} (H : HasDigitalHigherMDistCover m κ₂ μ g q) :
    HasDigitalHigherMDistCover m κ₁ μ (fun i ↦ g i ∘ e) q := by
  rcases H with ⟨X, huniv, hX⟩
  refine ⟨fun j ↦ e ⁻¹' X j, ?_, fun j i₁ i₂ ↦ ?_⟩
  · ext a₁
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (e a₁))
  · exact (hX j i₁ i₂).comp_right <|
      ((Iso.digitalContinuous e).comp
        (digitalContinuous_subtypeVal κ₁ (e ⁻¹' X j))).subtypeMk fun u ↦ u.2

/-- Pre-composing every map in `g : Fin n → A₂ → B` with a graph isomorphism `e : κ₁ ≃g κ₂`
preserves `digitalHigherMDist`. -/
theorem digitalHigherMDist_comp_iso {m : ℕ} {A₁ A₂ B : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ : SimpleGraph B} (e : κ₁ ≃g κ₂) {n : ℕ} (g : Fin n → A₂ → B) :
    digitalHigherMDist m κ₁ μ (fun i ↦ g i ∘ e) = digitalHigherMDist m κ₂ μ g := by
  refine le_antisymm (le_digitalHigherMDist_iff.mpr fun q hq ↦
    digitalHigherMDist_le_coe_iff.mpr (hasDigitalHigherMDistCover_of_iso_comp e hq)) ?_
  rw [le_digitalHigherMDist_iff]
  intro q hq
  have hcomp := hasDigitalHigherMDistCover_of_iso_comp e.symm hq
  have heq : (fun i ↦ (g i ∘ e) ∘ e.symm) = g :=
    funext fun i ↦ funext fun a₂ ↦ congrArg (g i) (e.apply_symm_apply a₂)
  rwa [heq, ← digitalHigherMDist_le_coe_iff] at hcomp

/-- Existence of a `(q + 1)`-subset cover `X₀, …, X_q` of `A` on each piece of which `h` and `k`
are digitally $m$-homotopic. -/
def HasDigitalMDistCover (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1) (fun x ↦ k x.1)

theorem hasDigitalMDistCover_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) (q : ℕ) : HasDigitalMDistCover m κ μ h k q =
      (∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧ ∀ j : Fin (q + 1),
        DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1) (fun x ↦ k x.1)) := rfl
@[simp, grind =] theorem hasDigitalMDistCover_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} {q : ℕ} : HasDigitalMDistCover m κ μ h k q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧ ∀ j : Fin (q + 1),
        DigitalMHomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1) (fun x ↦ k x.1) := Iff.rfl

/-- Upward monotonicity of `HasDigitalMDistCover` in the cover index `q`. -/
theorem HasDigitalMDistCover.mono {m : ℕ} {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h k : A → B} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (H : HasDigitalMDistCover m κ μ h k q₁) :
    HasDigitalMDistCover m κ μ h k q₂ :=
  exists_fin_cover_mono
    (fun U ↦ DigitalMHomotopic m (κ.induce U) μ (fun x ↦ h x.1) (fun x ↦ k x.1)) hq H

/-- Cover equivalence between `HasDigitalHigherMDistCover m κ μ ![h, k] q` and
`HasDigitalMDistCover m κ μ h k q` for digitally $(\kappa, \mu)$-continuous maps `h` and `k`. -/
theorem hasDigitalHigherMDistCover_pair_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} (hh : DigitalContinuous κ μ h)
    (hk : DigitalContinuous κ μ k) {q : ℕ} :
    HasDigitalHigherMDistCover m κ μ ![h, k] q ↔ HasDigitalMDistCover m κ μ h k q := by
  rw [hasDigitalHigherMDistCover_iff, hasDigitalMDistCover_iff]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  refine ⟨fun hall ↦ hall 0 1, fun hjk i₁ i₂ ↦ ?_⟩
  fin_cases i₁ <;> fin_cases i₂
  · exact DigitalMHomotopic.refl (hh.restrict (X j))
  · exact hjk
  · exact hjk.symm
  · exact DigitalMHomotopic.refl (hk.restrict (X j))

/-- The **digital $m$-homotopic distance** $\mathrm{D}_m(h, k; \kappa, \mu)$ in `ℕ∞` between two
maps `h, k : A → B`. -/
noncomputable def digitalMDist (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMDistCover m κ μ h k q })

theorem digitalMDist_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : digitalMDist m κ μ h k =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMDistCover m κ μ h k q }) := rfl

/-- `digitalMDist m κ μ h k ≤ (q : ℕ∞)` iff `HasDigitalMDistCover m κ μ h k q`. -/
theorem digitalMDist_le_coe_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h k : A → B} {q : ℕ} :
    digitalMDist m κ μ h k ≤ (q : ℕ∞) ↔ HasDigitalMDistCover m κ μ h k q :=
  sInf_natCast_le_coe_iff fun _ _ hq ↦ HasDigitalMDistCover.mono hq

/-- Lower bound characterization `x ≤ digitalMDist m κ μ h k` against all finite covers. -/
theorem le_digitalMDist_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h k : A → B} {x : ℕ∞} :
    x ≤ digitalMDist m κ μ h k ↔ ∀ q : ℕ, HasDigitalMDistCover m κ μ h k q → x ≤ (q : ℕ∞) :=
  le_sInf_natCast_iff

/-- For digitally $(\kappa, \mu)$-continuous maps `h` and `k`, `digitalHigherMDist m κ μ ![h, k]`
coincides with `digitalMDist m κ μ h k`. -/
@[simp] theorem digitalHigherMDist_pair {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} (hh : DigitalContinuous κ μ h)
    (hk : DigitalContinuous κ μ k) :
    digitalHigherMDist m κ μ ![h, k] = digitalMDist m κ μ h k := by
  simp_rw [digitalHigherMDist_def, digitalMDist_def, hasDigitalHigherMDistCover_pair_iff hh hk]

end DigitalMHomotopicDistance

/-! ### 4. Digital $m$-Category of Digital Maps and Digital Images -/

section DigitalMCategory

/-- Existence of a `(q + 1)`-subset cover `X₀, …, X_q` of `A` on each piece of which `h` restricts
to a digitally $m$-nullhomotopic map into `(B, μ)`. -/
def HasDigitalMapMCatCover (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), DigitalMNullhomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1)

theorem hasDigitalMapMCatCover_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) (q : ℕ) : HasDigitalMapMCatCover m κ μ h q =
      (∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), DigitalMNullhomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1)) := rfl
@[simp, grind =] theorem hasDigitalMapMCatCover_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} {q : ℕ} : HasDigitalMapMCatCover m κ μ h q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), DigitalMNullhomotopic m (κ.induce (X j)) μ (fun x ↦ h x.1) := Iff.rfl

/-- Upward monotonicity of `HasDigitalMapMCatCover` in the cover index `q`. -/
theorem HasDigitalMapMCatCover.mono {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (H : HasDigitalMapMCatCover m κ μ h q₁) : HasDigitalMapMCatCover m κ μ h q₂ :=
  exists_fin_cover_mono (fun U ↦ DigitalMNullhomotopic m (κ.induce U) μ (fun x ↦ h x.1)) hq H

/-- The **digital $m$-Lusternik–Schnirelmann category** $\mathrm{cat}_m(h; \kappa, \mu)$ of a map
`h : A → B` in `ℕ∞`. -/
noncomputable def digitalMapMCat (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapMCatCover m κ μ h q })

theorem digitalMapMCat_def (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : digitalMapMCat m κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapMCatCover m κ μ h q }) := rfl

/-- `digitalMapMCat m κ μ h ≤ (q : ℕ∞)` iff `HasDigitalMapMCatCover m κ μ h q`. -/
theorem digitalMapMCat_le_coe_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} {q : ℕ} :
    digitalMapMCat m κ μ h ≤ (q : ℕ∞) ↔ HasDigitalMapMCatCover m κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ hq ↦ HasDigitalMapMCatCover.mono hq

/-- Lower bound characterization `x ≤ digitalMapMCat m κ μ h` against all finite covers. -/
theorem le_digitalMapMCat_iff {m : ℕ} {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} {x : ℕ∞} :
    x ≤ digitalMapMCat m κ μ h ↔ ∀ q : ℕ, HasDigitalMapMCatCover m κ μ h q → x ≤ (q : ℕ∞) :=
  le_sInf_natCast_iff

/-- The **digital $m$-Lusternik–Schnirelmann category** $\mathrm{cat}_m(A, \kappa)$ of a digital
image `(A, κ)` in `ℕ∞`, defined as `digitalMapMCat m κ κ id`. -/
noncomputable def digitalMCat (m : ℕ) {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  digitalMapMCat m κ κ id

theorem digitalMCat_def (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMCat m κ = digitalMapMCat m κ κ id := rfl

/-- `digitalMCat m κ ≤ (q : ℕ∞)` iff `HasDigitalMapMCatCover m κ κ id q`. -/
theorem digitalMCat_le_coe_iff {m : ℕ} {A : Type*} {κ : SimpleGraph A} {q : ℕ} :
    digitalMCat m κ ≤ (q : ℕ∞) ↔ HasDigitalMapMCatCover m κ κ id q := digitalMapMCat_le_coe_iff

/-- Lower bound characterization `x ≤ digitalMCat m κ` against all finite covers. -/
theorem le_digitalMCat_iff {m : ℕ} {A : Type*} {κ : SimpleGraph A} {x : ℕ∞} :
    x ≤ digitalMCat m κ ↔ ∀ q : ℕ, HasDigitalMapMCatCover m κ κ id q → x ≤ (q : ℕ∞) :=
  le_digitalMapMCat_iff

@[simp] theorem digitalMapMCat_id (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMapMCat m κ κ id = digitalMCat m κ := rfl

end DigitalMCategory

/-! ### 5. Digital $m$-Topological Complexity of Images, Maps, and Higher Versions -/

section DigitalMTopologicalComplexity

/-- Motion-planning $m$-section condition on `U ⊆ E × B` for `h : E → B`: every digitally
continuous probe `φ : P → U` from a finite $m$-dimensional digital complex `(P, c_p)` (`1 ≤ p ≤ m`)
admits a step count `z : ℕ` and a digitally continuous path-space lift
`s : P → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ` with `π_h ∘ s ≃ Subtype.val ∘ φ`
in
`κ ⊠ μ`. -/
def HasDigitalMapMTCSectionOn (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (U : Set (E × B)) : Prop :=
  ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m →
    ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
      DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) ((κ ⊠ μ).induce U) φ →
      ∃ (z : ℕ) (s : ↥(P : Set (Fin m → ℤ))
        → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ),
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
          (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
          (fun x ↦ digitalMapPathEndpoints κ h z (s x)) (fun x ↦ (φ x).1)

theorem hasDigitalMapMTCSectionOn_def (m : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) (U : Set (E × B)) : HasDigitalMapMTCSectionOn m κ μ h U =
      (∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m
          → ℤ))) ((κ ⊠ μ).induce U) φ →
        ∃ (z : ℕ) (s : ↥(P : Set (Fin m → ℤ))
          → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ),
          DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
          DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s x)) (fun x ↦ (φ x).1)) := rfl
@[simp, grind =] theorem hasDigitalMapMTCSectionOn_iff {m : ℕ} {E B : Type*}
    {κ : SimpleGraph E} {μ : SimpleGraph B} {h : E → B} {U : Set (E × B)} :
    HasDigitalMapMTCSectionOn m κ μ h U ↔
      ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m
          → ℤ))) ((κ ⊠ μ).induce U) φ →
        ∃ (z : ℕ) (s : ↥(P : Set (Fin m → ℤ))
          → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ),
          DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ)))
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
          DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s x)) (fun x ↦ (φ x).1) := Iff.rfl

/-- Literal universal-`s` subset predicate from the source text on `U ⊆ E × B` at step length `z`:
every probe `φ : P → U` from a finite $m$-dimensional digital complex and **every** digitally
continuous map `s : U → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ` satisfy
`π_h ∘ s ∘ φ ≃ Subtype.val ∘ φ` in `κ ⊠ μ`. -/
def HasLiteralUnivMTCSectionOn (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (z : ℕ) (U : Set (E × B)) : Prop :=
  ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m →
    ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
      DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) ((κ ⊠ μ).induce U) φ →
      ∀ s : U → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ,
        DigitalContinuous ((κ ⊠ μ).induce U) (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s →
        DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
          (fun x ↦ digitalMapPathEndpoints κ h z (s (φ x))) (fun x ↦ (φ x).1)

theorem hasLiteralUnivMTCSectionOn_def (m : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) (z : ℕ) (U : Set (E × B)) :
    HasLiteralUnivMTCSectionOn m κ μ h z U =
      (∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m
          → ℤ))) ((κ ⊠ μ).induce U) φ →
        ∀ s : U → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ,
          DigitalContinuous ((κ ⊠ μ).induce U)
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s →
          DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s (φ x))) (fun x ↦ (φ x).1)) := rfl
/-- Equivalence unfolding `HasLiteralUnivMTCSectionOn`. -/
@[grind =] theorem hasLiteralUnivMTCSectionOn_iff {m : ℕ} {E B : Type*}
    {κ : SimpleGraph E} {μ : SimpleGraph B} {h : E → B} {z : ℕ} {U : Set (E × B)} :
    HasLiteralUnivMTCSectionOn m κ μ h z U ↔
      ∀ (P : Finset (Fin m → ℤ)) (p : ℕ), 1 ≤ p → p ≤ m → ∀ φ : ↥(P : Set (Fin m → ℤ)) → U,
        DigitalContinuous ((digitalGridGraph m p).induce (P : Set (Fin m
          → ℤ))) ((κ ⊠ μ).induce U) φ →
        ∀ s : U → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ,
          DigitalContinuous ((κ ⊠ μ).induce U)
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s →
          DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s (φ x))) (fun x ↦ (φ x).1) := Iff.rfl

/-- Existence of a `(q + 1)`-subset cover `X₀, …, X_q` of `E × B` each piece of which satisfies
`HasDigitalMapMTCSectionOn m κ μ h`. -/
def HasDigitalMapMTCCover (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), HasDigitalMapMTCSectionOn m κ μ h (X j)

theorem hasDigitalMapMTCCover_def (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (q : ℕ) : HasDigitalMapMTCCover m κ μ h q =
      (∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), HasDigitalMapMTCSectionOn m κ μ h (X j)) := rfl
@[simp, grind =] theorem hasDigitalMapMTCCover_iff {m : ℕ} {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} {q : ℕ} : HasDigitalMapMTCCover m κ μ h q ↔
      ∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), HasDigitalMapMTCSectionOn m κ μ h (X j) := Iff.rfl

/-- Upward monotonicity of `HasDigitalMapMTCCover` in the cover index `q`. -/
theorem HasDigitalMapMTCCover.mono {m : ℕ} {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (H : HasDigitalMapMTCCover m κ μ h q₁) :
    HasDigitalMapMTCCover m κ μ h q₂ :=
  exists_fin_cover_mono (HasDigitalMapMTCSectionOn m κ μ h) hq H

/-- The **digital $m$-topological complexity** $\mathrm{TC}^m(h; \kappa, \mu)$ of a map `h : E → B`
in `ℕ∞`. -/
noncomputable def digitalMapMTC (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapMTCCover m κ μ h q })

theorem digitalMapMTC_def (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : digitalMapMTC m κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapMTCCover m κ μ h q }) := rfl

/-- `digitalMapMTC m κ μ h ≤ (q : ℕ∞)` iff `HasDigitalMapMTCCover m κ μ h q`. -/
theorem digitalMapMTC_le_coe_iff {m : ℕ} {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} {q : ℕ} :
    digitalMapMTC m κ μ h ≤ (q : ℕ∞) ↔ HasDigitalMapMTCCover m κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ hq ↦ HasDigitalMapMTCCover.mono hq

/-- Lower bound characterization `x ≤ digitalMapMTC m κ μ h` against all finite covers. -/
theorem le_digitalMapMTC_iff {m : ℕ} {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} {x : ℕ∞} :
    x ≤ digitalMapMTC m κ μ h ↔ ∀ q : ℕ, HasDigitalMapMTCCover m κ μ h q → x ≤ (q : ℕ∞) :=
  le_sInf_natCast_iff

/-- The **digital $m$-topological complexity** $\mathrm{TC}^m(A, \kappa)$ of a digital image
`(A, κ)` in `ℕ∞`, defined as `digitalMapMTC m κ κ id`. -/
noncomputable def digitalMTC (m : ℕ) {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  digitalMapMTC m κ κ id

theorem digitalMTC_def (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMTC m κ = digitalMapMTC m κ κ id := rfl

/-- `digitalMTC m κ ≤ (q : ℕ∞)` iff `HasDigitalMapMTCCover m κ κ id q`. -/
theorem digitalMTC_le_coe_iff {m : ℕ} {A : Type*} {κ : SimpleGraph A} {q : ℕ} :
    digitalMTC m κ ≤ (q : ℕ∞) ↔ HasDigitalMapMTCCover m κ κ id q := digitalMapMTC_le_coe_iff

/-- Lower bound characterization `x ≤ digitalMTC m κ` against all finite covers. -/
theorem le_digitalMTC_iff {m : ℕ} {A : Type*} {κ : SimpleGraph A} {x : ℕ∞} :
    x ≤ digitalMTC m κ ↔ ∀ q : ℕ, HasDigitalMapMTCCover m κ κ id q → x ≤ (q : ℕ∞) :=
  le_digitalMapMTC_iff

@[simp] theorem digitalMapMTC_id (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMapMTC m κ κ id = digitalMTC m κ := rfl

/-- **Higher digital $m$-topological complexity** $n\text{-}\mathrm{TC}^m(A, \kappa)$ in `ℕ∞`:
`1` when `n = 1`, and $\mathrm{D}_m(\mathrm{pr}_1, \dots, \mathrm{pr}_n)$ on the `n`-fold strong
product `strongPi (fun _ : Fin n ↦ κ)` otherwise. -/
noncomputable def digitalHigherMTC (m n : ℕ) {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  if n = 1 then 1 else digitalHigherMDist m (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i)

theorem digitalHigherMTC_def (m n : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherMTC m n κ =
      if n = 1 then 1 else digitalHigherMDist m (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i) :=
  rfl
@[simp] theorem digitalHigherMTC_one (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherMTC m 1 κ = 1 := rfl

/-- For `n ≠ 1`, `digitalHigherMTC m n κ` is the digital higher $m$-homotopic distance between the
coordinate projections `(Fin n → A) → A`. -/
theorem digitalHigherMTC_of_ne_one {m n : ℕ} {A : Type*} (κ : SimpleGraph A) (hn : n ≠ 1) :
    digitalHigherMTC m n κ =
      digitalHigherMDist m (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i) := by
  simp [digitalHigherMTC_def, hn]

/-- Domain-product higher map $m$-complexity $\mathrm{D}_m(h \circ \mathrm{pr}_1, \dots,
h \circ \mathrm{pr}_n)$ on `strongPi (fun _ : Fin n ↦ κ)` into `(B, μ)`. -/
noncomputable def digitalDomHigherMapMTC (m n : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) : ℕ∞ :=
  digitalHigherMDist m (strongPi fun _ : Fin n ↦ κ) μ (fun i x ↦ h (x i))

theorem digitalDomHigherMapMTC_def (m n : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) : digitalDomHigherMapMTC m n κ μ h =
      digitalHigherMDist m (strongPi fun _ : Fin n ↦ κ) μ (fun i x ↦ h (x i)) := rfl

/-- Binary domain-product map $m$-complexity $\mathrm{D}_m(h \circ \mathrm{pr}_1,
h \circ \mathrm{pr}_2)$ on `κ ⊠ κ` into `(B, μ)`. -/
noncomputable def digitalDomMapMTC (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : ℕ∞ :=
  digitalMDist m (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd)

theorem digitalDomMapMTC_def (m : ℕ) {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) :
    digitalDomMapMTC m κ μ h = digitalMDist m (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd) := rfl

/-- At `n = 2`, `digitalDomHigherMapMTC m 2 κ μ h` agrees with `digitalDomMapMTC m κ μ h` for any
digitally $(\kappa, \mu)$-continuous map `h : E → B`. -/
theorem digitalDomHigherMapMTC_two {m : ℕ} {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} (hh : DigitalContinuous κ μ h) :
    digitalDomHigherMapMTC m 2 κ μ h = digitalDomMapMTC m κ μ h := by
  rw [digitalDomHigherMapMTC_def, digitalDomMapMTC_def]
  have hfn : (fun (i : Fin 2) (x : Fin 2 → E) ↦ h (x i)) =
      fun i ↦ ![h ∘ Prod.fst, h ∘ Prod.snd] i ∘ strongPiFinTwoIso κ := by
    ext i x; fin_cases i <;> rfl
  rw [hfn, digitalHigherMDist_comp_iso (strongPiFinTwoIso κ),
    digitalHigherMDist_pair (hh.comp (digitalContinuous_fst κ κ))
      (hh.comp (digitalContinuous_snd κ κ))]

/-- At `n = 2`, `digitalHigherMTC m 2 κ` equals `digitalMDist m (κ ⊠ κ) κ Prod.fst Prod.snd`. -/
theorem digitalHigherMTC_two (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherMTC m 2 κ = digitalMDist m (κ ⊠ κ) κ Prod.fst Prod.snd :=
  digitalDomHigherMapMTC_two (digitalContinuous_id κ)

end DigitalMTopologicalComplexity

/-! ### 6. Digital $m$-Homotopy Equivalence and Digital Fiber $m$-Homotopy Equivalence -/

section DigitalMHomotopyEquivalences

/-- Bundled digital $(\kappa, \mu)$-$m$-homotopy equivalence between `(A, κ)` and `(B, μ)`. -/
@[ext] structure DigitalMHomotopyEquiv (m : ℕ) {A B : Type*}
    (κ : SimpleGraph A) (μ : SimpleGraph B) where
  /-- Forward digitally continuous map. -/
  toFun : A → B
  /-- $m$-homotopy-inverse digitally continuous map. -/
  invFun : B → A
  /-- Digital continuity of `toFun` from `κ` to `μ`. -/
  digitalContinuous_toFun : DigitalContinuous κ μ toFun
  /-- Digital continuity of `invFun` from `μ` to `κ`. -/
  digitalContinuous_invFun : DigitalContinuous μ κ invFun
  /-- `invFun ∘ toFun` is digitally $(\kappa, \kappa)$-$m$-homotopic to `id`. -/
  left_inv : DigitalMHomotopic m κ κ (invFun ∘ toFun) id
  /-- `toFun ∘ invFun` is digitally $(\mu, \mu)$-$m$-homotopic to `id`. -/
  right_inv : DigitalMHomotopic m μ μ (toFun ∘ invFun) id

/-- Identity digital $m$-homotopy equivalence on `(A, κ)`. -/
@[simps] def DigitalMHomotopyEquiv.refl (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    DigitalMHomotopyEquiv m κ κ :=
  ⟨id, id, digitalContinuous_id κ, digitalContinuous_id κ,
    DigitalMHomotopic.refl (digitalContinuous_id κ),
    DigitalMHomotopic.refl (digitalContinuous_id κ)⟩

/-- Symmetry ($m$-homotopy inverse) of a `DigitalMHomotopyEquiv`. -/
@[simps] def DigitalMHomotopyEquiv.symm {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} (e : DigitalMHomotopyEquiv m κ μ) : DigitalMHomotopyEquiv m μ κ :=
  ⟨e.invFun, e.toFun, e.digitalContinuous_invFun, e.digitalContinuous_toFun,
    e.right_inv, e.left_inv⟩

/-- Composition of digital $m$-homotopy equivalences. -/
@[simps] def DigitalMHomotopyEquiv.trans {m : ℕ} {A B C : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {ν : SimpleGraph C} (e₁ : DigitalMHomotopyEquiv m κ μ)
    (e₂ : DigitalMHomotopyEquiv m μ ν) : DigitalMHomotopyEquiv m κ ν where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  digitalContinuous_toFun := e₂.digitalContinuous_toFun.comp e₁.digitalContinuous_toFun
  digitalContinuous_invFun := e₁.digitalContinuous_invFun.comp e₂.digitalContinuous_invFun
  left_inv := (DigitalMHomotopic.comp_left e₁.digitalContinuous_invFun
    (e₂.left_inv.comp_right e₁.digitalContinuous_toFun)).trans e₁.left_inv
  right_inv := (DigitalMHomotopic.comp_left e₂.digitalContinuous_toFun
    (e₁.right_inv.comp_right e₂.digitalContinuous_invFun)).trans e₂.right_inv

/-- Indexed strong-product congruence for `DigitalMHomotopyEquiv` over a finite index type `ι`. -/
@[simps] def DigitalMHomotopyEquiv.piCongr {m : ℕ} {ι : Type*} [Finite ι] {V W : ι → Type*}
    {G : (i : ι) → SimpleGraph (V i)} {H : (i : ι) → SimpleGraph (W i)}
    (e : ∀ i, DigitalMHomotopyEquiv m (G i) (H i)) :
    DigitalMHomotopyEquiv m (strongPi G) (strongPi H) :=
  ⟨fun x i ↦ (e i).toFun (x i), fun y i ↦ (e i).invFun (y i),
    digitalContinuous_piMap fun i ↦ (e i).digitalContinuous_toFun,
    digitalContinuous_piMap fun i ↦ (e i).digitalContinuous_invFun,
    DigitalMHomotopic.piMap fun i ↦ (e i).left_inv,
    DigitalMHomotopic.piMap fun i ↦ (e i).right_inv⟩

/-- Every `DigitalHomotopyEquiv κ μ` induces a `DigitalMHomotopyEquiv m κ μ` for any `m : ℕ`. -/
@[simps] def toDigitalMHomotopyEquiv {m : ℕ} {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} (e : DigitalHomotopyEquiv κ μ) :
    DigitalMHomotopyEquiv m κ μ :=
  ⟨e.toFun, e.invFun, e.digitalContinuous_toFun, e.digitalContinuous_invFun,
    digitalMHomotopic_of_digitalHomotopic e.left_inv,
    digitalMHomotopic_of_digitalHomotopic e.right_inv⟩

/-- Bundled digital fiber $m$-homotopy equivalence over `(C, μ)` between digitally continuous maps
`h : (A, κ₁) → (C, μ)` and `k : (B, κ₂) → (C, μ)`. -/
@[ext] structure DigitalFiberMHomotopyEquiv (m : ℕ) {A B C : Type*}
    (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B) (μ : SimpleGraph C)
    (h : A → C) (k : B → C) where
  /-- Forward fiberwise map `A → B`. -/
  toFun : A → B
  /-- Inverse fiberwise map `B → A`. -/
  invFun : B → A
  /-- Digital continuity of the left projection `h : A → C`. -/
  digitalContinuous_left : DigitalContinuous κ₁ μ h
  /-- Digital continuity of the right projection `k : B → C`. -/
  digitalContinuous_right : DigitalContinuous κ₂ μ k
  /-- Digital continuity of `toFun` from `κ₁` to `κ₂`. -/
  digitalContinuous_toFun : DigitalContinuous κ₁ κ₂ toFun
  /-- Digital continuity of `invFun` from `κ₂` to `κ₁`. -/
  digitalContinuous_invFun : DigitalContinuous κ₂ κ₁ invFun
  /-- Strict triangle identity `k ∘ toFun = h`. -/
  comp_toFun : k ∘ toFun = h
  /-- Strict triangle identity `h ∘ invFun = k`. -/
  comp_invFun : h ∘ invFun = k
  /-- `invFun ∘ toFun` is digitally $(\kappa_1, \kappa_1)$-$m$-homotopic to `id`. -/
  left_inv : DigitalMHomotopic m κ₁ κ₁ (invFun ∘ toFun) id
  /-- `toFun ∘ invFun` is digitally $(\kappa_2, \kappa_2)$-$m$-homotopic to `id`. -/
  right_inv : DigitalMHomotopic m κ₂ κ₂ (toFun ∘ invFun) id

/-- Underlying `DigitalMHomotopyEquiv m κ₁ κ₂` of a `DigitalFiberMHomotopyEquiv`. -/
@[simps] def DigitalFiberMHomotopyEquiv.toDigitalMHomotopyEquiv {m : ℕ} {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C} {h : A → C} {k : B → C}
    (e : DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k) : DigitalMHomotopyEquiv m κ₁ κ₂ :=
  ⟨e.toFun, e.invFun, e.digitalContinuous_toFun, e.digitalContinuous_invFun,
    e.left_inv, e.right_inv⟩

/-- Identity digital fiber $m$-homotopy equivalence on a digitally $(\kappa_1, \mu)$-continuous map
`h : A → C`. -/
@[simps] def DigitalFiberMHomotopyEquiv.refl (m : ℕ) {A C : Type*} {κ₁ : SimpleGraph A}
    {μ : SimpleGraph C} {h : A → C} (hh : DigitalContinuous κ₁ μ h) :
    DigitalFiberMHomotopyEquiv m κ₁ κ₁ μ h h :=
  ⟨id, id, hh, hh, digitalContinuous_id κ₁, digitalContinuous_id κ₁, rfl, rfl,
    DigitalMHomotopic.refl (digitalContinuous_id κ₁),
    DigitalMHomotopic.refl (digitalContinuous_id κ₁)⟩

/-- Symmetry of `DigitalFiberMHomotopyEquiv`. -/
@[simps] def DigitalFiberMHomotopyEquiv.symm {m : ℕ} {A B C : Type*} {κ₁ : SimpleGraph A}
    {κ₂ : SimpleGraph B} {μ : SimpleGraph C} {h : A → C} {k : B → C}
    (e : DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k) :
    DigitalFiberMHomotopyEquiv m κ₂ κ₁ μ k h :=
  ⟨e.invFun, e.toFun, e.digitalContinuous_right, e.digitalContinuous_left,
    e.digitalContinuous_invFun, e.digitalContinuous_toFun, e.comp_invFun, e.comp_toFun,
    e.right_inv, e.left_inv⟩

/-- Composition of digital fiber $m$-homotopy equivalences over `(C, μ)`. -/
@[simps] def DigitalFiberMHomotopyEquiv.trans {m : ℕ} {A₁ A₂ A₃ C : Type*}
    {κ₁ : SimpleGraph A₁} {κ₂ : SimpleGraph A₂} {κ₃ : SimpleGraph A₃} {μ : SimpleGraph C}
    {h₁ : A₁ → C} {h₂ : A₂ → C} {h₃ : A₃ → C}
    (e₁ : DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h₁ h₂)
    (e₂ : DigitalFiberMHomotopyEquiv m κ₂ κ₃ μ h₂ h₃) :
    DigitalFiberMHomotopyEquiv m κ₁ κ₃ μ h₁ h₃ where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  digitalContinuous_left := e₁.digitalContinuous_left
  digitalContinuous_right := e₂.digitalContinuous_right
  digitalContinuous_toFun := e₂.digitalContinuous_toFun.comp e₁.digitalContinuous_toFun
  digitalContinuous_invFun := e₁.digitalContinuous_invFun.comp e₂.digitalContinuous_invFun
  comp_toFun := by rw [← Function.comp_assoc, e₂.comp_toFun, e₁.comp_toFun]
  comp_invFun := by rw [← Function.comp_assoc, e₁.comp_invFun, e₂.comp_invFun]
  left_inv := (e₁.toDigitalMHomotopyEquiv.trans e₂.toDigitalMHomotopyEquiv).left_inv
  right_inv := (e₁.toDigitalMHomotopyEquiv.trans e₂.toDigitalMHomotopyEquiv).right_inv

/-- Every `DigitalFiberHomotopyEquiv κ₁ κ₂ μ h k` induces a
`DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k` for any `m : ℕ`. -/
@[simps] def toDigitalFiberMHomotopyEquiv {m : ℕ} {A B C : Type*}
    {κ₁ : SimpleGraph A} {κ₂ : SimpleGraph B} {μ : SimpleGraph C} {h : A → C} {k : B → C}
    (e : DigitalFiberHomotopyEquiv κ₁ κ₂ μ h k) :
    DigitalFiberMHomotopyEquiv m κ₁ κ₂ μ h k :=
  ⟨e.toFun, e.invFun, e.digitalContinuous_left, e.digitalContinuous_right,
    e.digitalContinuous_toFun, e.digitalContinuous_invFun, e.comp_toFun, e.comp_invFun,
    digitalMHomotopic_of_digitalHomotopic e.left_inv,
    digitalMHomotopic_of_digitalHomotopic e.right_inv⟩

end DigitalMHomotopyEquivalences

end Papers.arxiv_2408_15596
