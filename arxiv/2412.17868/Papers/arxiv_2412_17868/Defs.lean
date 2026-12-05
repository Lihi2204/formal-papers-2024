module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Translated
   Product and Answering Sahasrabudhe's Conjecture", arXiv:2412.17868 (v3),
   https://arxiv.org/abs/2412.17868v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Combinatorics.Hindman
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet

import Mathlib.Data.Fintype.Card

/-!
# Definitions for Monochromatic Translated Products

Basic Ramsey-theoretic definitions and carrier bridges for Sayan Goswami's paper
*Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture*
(`arXiv:2412.17868v3`).

## Main declarations

- `Papers.arxiv_2412_17868.IsMonochromatic`: a subset `F` is monochromatic under a coloring `c`.
- `Papers.arxiv_2412_17868.IsWeaklyPartitionRegular`: a family of subsets admits a monochromatic
  member under every finite coloring (called *partition regular* in the paper).
- `Papers.arxiv_2412_17868.translatedProductSet`,
  `Papers.arxiv_2412_17868.translatedProductFamily`: the four-element translated product
  configuration `{a, b, a * b, a * (b + 1)}` in `ℕ+` and its family.
- `Papers.arxiv_2412_17868.hindmanQuotientSet`,
  `Papers.arxiv_2412_17868.hindmanQuotientFamily`: the Hindman quotient configuration
  `{x, y, x + y, y / x}` in `ℕ+` (for `x ∣ y`) and its family.
- `Papers.arxiv_2412_17868.sahasrabudheTripleSet`,
  `Papers.arxiv_2412_17868.sahasrabudheFamily`: the configuration `{a, b, a * (b + 1)}` in `ℕ+`
  and its family.
- `Papers.arxiv_2412_17868.SahasrabudheConjecture`: Sahasrabudhe's 2017 conjecture asserting
  existence of a finite coloring of `ℕ+` avoiding monochromatic `{a, b, a * (b + 1)}`.
- Carrier-correspondence lemmas linking `Set.IsIPSet`, `Set.IsIPrSet`, `Set.leftAddPreimageSet`,
  and `Set.leftPreimageSet` on `ℕ+` to the notation of Definition 1.

## Source correspondence

- Section 1 (`Sayan__1_.tex:104`): monochromaticity and weak partition regularity.
- Abstract and Section 1 (`Sayan__1_.tex:96, 118-130`, Theorem 1): Sahasrabudhe's conjecture,
  Hindman quotient configuration `{x, y, x + y, y / x}`, and translated product pattern
  `{a, b, a * b, a * (b + 1)}`.
- Section 2 (`Sayan__1_.tex:140-156`, Definition 1): finite sums `FS`, `IP` sets, `IP_R` sets,
  additive shifts `-y + A`, and multiplicative preimages `y⁻¹ A` on positive integers `ℕ+`.
-/

public section

namespace Papers.arxiv_2412_17868

/-! ### 1. Monochromaticity and weak partition regularity -/

section Monochromatic

variable {α κ κ' : Type*}

/-- A subset `F : Set α` is *monochromatic* under a coloring `c : α → κ` if there exists a single
color `col : κ` assigned to every element of `F`. -/
def IsMonochromatic (c : α → κ) (F : Set α) : Prop :=
  ∃ col : κ, ∀ x ∈ F, c x = col

/-- Equivalence characterization of `IsMonochromatic`. -/
theorem isMonochromatic_iff {c : α → κ} {F : Set α} :
    IsMonochromatic c F ↔ ∃ col : κ, ∀ x ∈ F, c x = col := by rfl

/-- Monochromaticity is downward closed under set inclusion. -/
theorem IsMonochromatic.mono {c : α → κ} {F G : Set α}
    (hG : IsMonochromatic c G) (hFG : F ⊆ G) : IsMonochromatic c F := by
  obtain ⟨col, hcol⟩ := hG
  exact ⟨col, fun x hx ↦ hcol x (hFG hx)⟩

/-- Post-composing a coloring preserves monochromaticity. -/
theorem IsMonochromatic.comp_left {c : α → κ} {F : Set α}
    (h : IsMonochromatic c F) (g : κ → κ') : IsMonochromatic (g ∘ c) F := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨g col, fun x hx ↦ congrArg g (hcol x hx)⟩

/-- Reindexing colors along an equivalence preserves monochromaticity. -/
theorem isMonochromatic_comp_equiv_iff (e : κ ≃ κ') (c : α → κ) (F : Set α) :
    IsMonochromatic (e ∘ c) F ↔ IsMonochromatic c F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left e⟩
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h.comp_left e.symm

/-- A nonempty set is monochromatic if and only if the coloring is constant on pairs in the set. -/
theorem isMonochromatic_iff_pairwise_eq {c : α → κ} {F : Set α} (hF : F.Nonempty) :
    IsMonochromatic c F ↔ ∀ x ∈ F, ∀ y ∈ F, c x = c y := by
  constructor
  · rintro ⟨col, hcol⟩ x hx y hy
    rw [hcol x hx, hcol y hy]
  · intro h
    obtain ⟨x₀, hx₀⟩ := hF
    exact ⟨c x₀, fun x hx ↦ h x hx x₀ hx₀⟩

end Monochromatic

section WeaklyPartitionRegular

variable {α : Type*}

/-- A family `ℱ : Set (Set α)` is *weakly partition regular* (simply called *partition regular*
in the paper) if every finite coloring of `α` admits a monochromatic member `F ∈ ℱ`. -/
def IsWeaklyPartitionRegular (ℱ : Set (Set α)) : Prop :=
  ∀ (κ : Type) [Finite κ] (c : α → κ), ∃ F ∈ ℱ, IsMonochromatic c F

/-- Equivalence characterization of `IsWeaklyPartitionRegular`. -/
theorem isWeaklyPartitionRegular_iff {ℱ : Set (Set α)} :
    IsWeaklyPartitionRegular ℱ ↔
      ∀ (κ : Type) [Finite κ] (c : α → κ), ∃ F ∈ ℱ, IsMonochromatic c F := by rfl

/-- Equivalence between arbitrary finite color types and colorings valued in `Fin r`. -/
theorem isWeaklyPartitionRegular_iff_fin {ℱ : Set (Set α)} :
    IsWeaklyPartitionRegular ℱ ↔
      ∀ (r : ℕ) (c : α → Fin r), ∃ F ∈ ℱ, IsMonochromatic c F := by
  constructor
  · intro h r c
    exact h (Fin r) c
  · intro h κ _ c
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    obtain ⟨F, hF, hmono⟩ := h r (e ∘ c)
    exact ⟨F, hF, (isMonochromatic_comp_equiv_iff e c F).mp hmono⟩

/-- Universe-polymorphic elimination for `IsWeaklyPartitionRegular`: any coloring into a finite
type `κ` in any universe admits a monochromatic member of `ℱ`. -/
theorem IsWeaklyPartitionRegular.exists_monochromatic {ℱ : Set (Set α)}
    (hℱ : IsWeaklyPartitionRegular ℱ) {κ : Type*} [Finite κ] (c : α → κ) :
    ∃ F ∈ ℱ, IsMonochromatic c F := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨F, hF, hmono⟩ := isWeaklyPartitionRegular_iff_fin.mp hℱ r (e ∘ c)
  exact ⟨F, hF, (isMonochromatic_comp_equiv_iff e c F).mp hmono⟩

/-- Upward closure of weak partition regularity in the family `ℱ`. -/
theorem IsWeaklyPartitionRegular.mono {ℱ 𝒢 : Set (Set α)}
    (hℱ : IsWeaklyPartitionRegular ℱ) (hsub : ℱ ⊆ 𝒢) : IsWeaklyPartitionRegular 𝒢 := by
  intro κ _ c
  obtain ⟨F, hF, hmono⟩ := hℱ κ c
  exact ⟨F, hsub hF, hmono⟩

/-- Characterization of weak partition regularity in terms of finite covers of `α`. -/
theorem isWeaklyPartitionRegular_iff_finite_cover {ℱ : Set (Set α)} :
    IsWeaklyPartitionRegular ℱ ↔
      ∀ (r : ℕ) (A : Fin r → Set α), (⋃ i, A i) = Set.univ →
        ∃ i : Fin r, ∃ F ∈ ℱ, F ⊆ A i := by
  classical
  rw [isWeaklyPartitionRegular_iff_fin]
  constructor
  · intro h r A hcov
    have hmem : ∀ x : α, ∃ i : Fin r, x ∈ A i := by
      intro x
      have hx : x ∈ ⋃ i, A i := by rw [hcov]; exact Set.mem_univ x
      exact Set.mem_iUnion.mp hx
    let c : α → Fin r := fun x ↦ (hmem x).choose
    obtain ⟨F, hF, col, hcol⟩ := h r c
    refine ⟨col, F, hF, fun x hx ↦ ?_⟩
    have hcx : c x = col := hcol x hx
    rw [← hcx]
    exact (hmem x).choose_spec
  · intro h r c
    have hcov : (⋃ i : Fin r, {x : α | c x = i}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨c x, rfl⟩
    obtain ⟨i, F, hF, hsub⟩ := h r (fun i ↦ {x : α | c x = i}) hcov
    exact ⟨F, hF, i, fun x hx ↦ hsub hx⟩

/-- Characterization of weak partition regularity in terms of finite disjoint partitions of `α`. -/
theorem isWeaklyPartitionRegular_iff_finite_partition {ℱ : Set (Set α)} :
    IsWeaklyPartitionRegular ℱ ↔
      ∀ (r : ℕ) (A : Fin r → Set α),
        Pairwise (Function.onFun Disjoint A) → (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ∃ F ∈ ℱ, F ⊆ A i := by
  constructor
  · intro h r A _ hcov
    exact (isWeaklyPartitionRegular_iff_finite_cover.mp h) r A hcov
  · intro h
    rw [isWeaklyPartitionRegular_iff_fin]
    intro r c
    have hdisj : Pairwise (Function.onFun Disjoint (fun i : Fin r ↦ {x : α | c x = i})) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      exact hij (hxi.symm.trans hxj)
    have hpart : (⋃ i : Fin r, {x : α | c x = i}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨c x, rfl⟩
    obtain ⟨i, F, hF, hsub⟩ := h r (fun i ↦ {x : α | c x = i}) hdisj hpart
    exact ⟨F, hF, i, fun x hx ↦ hsub hx⟩

end WeaklyPartitionRegular

/-! ### 2. Translated product configurations and Sahasrabudhe's conjecture -/

section Configurations

/-- The translated product configuration `{a, b, a * b, a * (b + 1)}` in `ℕ+`. -/
def translatedProductSet (a b : ℕ+) : Set ℕ+ :=
  {a, b, a * b, a * (b + 1)}

/-- Definitional unfolding of `translatedProductSet`. -/
theorem translatedProductSet_def (a b : ℕ+) :
    translatedProductSet a b = {a, b, a * b, a * (b + 1)} := by rfl

@[simp, grind =] theorem mem_translatedProductSet_iff {a b x : ℕ+} :
    x ∈ translatedProductSet a b ↔
      x = a ∨ x = b ∨ x = a * b ∨ x = a * (b + 1) := by
  simp only [translatedProductSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- A translated product configuration `{a, b, a * b, a * (b + 1)}` is monochromatic under `c` if
and only if all four elements receive the same color. -/
theorem isMonochromatic_translatedProductSet_iff {κ : Type*} {c : ℕ+ → κ} {a b : ℕ+} :
    IsMonochromatic c (translatedProductSet a b) ↔
      ∃ col : κ, c a = col ∧ c b = col ∧ c (a * b) = col ∧ c (a * (b + 1)) = col := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨col,
      hcol a (by simp),
      hcol b (by simp),
      hcol (a * b) (by simp),
      hcol (a * (b + 1)) (by simp)⟩
  · rintro ⟨col, ha, hb, hab, hab1⟩
    refine ⟨col, fun x hx ↦ ?_⟩
    rcases mem_translatedProductSet_iff.mp hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hab
    · exact hab1

/-- The family of all translated product configurations `{a, b, a * b, a * (b + 1)}` in `ℕ+`. -/
def translatedProductFamily : Set (Set ℕ+) :=
  {F : Set ℕ+ | ∃ a b : ℕ+, F = translatedProductSet a b}

/-- Definitional unfolding of `translatedProductFamily`. -/
theorem translatedProductFamily_def :
    translatedProductFamily = {F : Set ℕ+ | ∃ a b : ℕ+, F = translatedProductSet a b} := by rfl

/-- Membership characterization for `translatedProductFamily`. -/
theorem mem_translatedProductFamily_iff {F : Set ℕ+} :
    F ∈ translatedProductFamily ↔ ∃ a b : ℕ+, F = translatedProductSet a b := by rfl

/-- The Hindman quotient configuration `{x, y, x + y, y / x}` in `ℕ+` for `x ∣ y`, obtained from
`{a, b, a * b, a * (b + 1)}` under `a = x` and `a * b = y`. -/
def hindmanQuotientSet (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)) : Set ℕ+ :=
  {x, y, x + y, Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos)}

/-- Definitional unfolding of `hindmanQuotientSet`. -/
theorem hindmanQuotientSet_def (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)) :
    hindmanQuotientSet x y hdiv =
      {x, y, x + y,
        Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos)} := by
  rfl

@[simp, grind =] theorem mem_hindmanQuotientSet_iff {x y z : ℕ+} {hdiv : (x : ℕ) ∣ (y : ℕ)} :
    z ∈ hindmanQuotientSet x y hdiv ↔
      z = x ∨ z = y ∨ z = x + y ∨
        z = Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos) := by
  simp only [hindmanQuotientSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- A Hindman quotient configuration `{x, y, x + y, y / x}` is monochromatic under `c` if and
only if all four elements receive the same color. -/
theorem isMonochromatic_hindmanQuotientSet_iff {κ : Type*} {c : ℕ+ → κ} {x y : ℕ+}
    {hdiv : (x : ℕ) ∣ (y : ℕ)} :
    IsMonochromatic c (hindmanQuotientSet x y hdiv) ↔
      ∃ col : κ, c x = col ∧ c y = col ∧ c (x + y) = col ∧
        c (Nat.toPNat ((y : ℕ) / (x : ℕ))
          (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos)) = col := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨col,
      hcol x (by simp),
      hcol y (by simp),
      hcol (x + y) (by simp),
      hcol (Nat.toPNat ((y : ℕ) / (x : ℕ))
        (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos)) (by simp)⟩
  · rintro ⟨col, hx, hy, hxy, hdiv_col⟩
    refine ⟨col, fun z hz ↦ ?_⟩
    rcases mem_hindmanQuotientSet_iff.mp hz with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hxy
    · exact hdiv_col

/-- Under `a = x` and `a * b = y` (with `b = y / x`), the Hindman quotient configuration
`{x, y, x + y, y / x}` coincides with `translatedProductSet x (y / x)`. -/
theorem hindmanQuotientSet_eq_translatedProductSet {x y : ℕ+} (hdiv : (x : ℕ) ∣ (y : ℕ)) :
    hindmanQuotientSet x y hdiv =
      translatedProductSet x
        (Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos)) := by
  have hxq :
      x * Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos) = y := by
    apply PNat.eq
    change (x : ℕ) * ((y : ℕ) / (x : ℕ)) = (y : ℕ)
    exact Nat.mul_div_cancel' hdiv
  have hxq1 :
      x * (Nat.toPNat ((y : ℕ) / (x : ℕ))
        (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos) + 1) = x + y := by
    apply PNat.eq
    change (x : ℕ) * ((y : ℕ) / (x : ℕ) + 1) = (x : ℕ) + (y : ℕ)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_div_cancel' hdiv, Nat.add_comm]
  ext z
  simp only [mem_hindmanQuotientSet_iff, mem_translatedProductSet_iff, hxq, hxq1]
  tauto

/-- Rewriting `y = a * b` identifies `hindmanQuotientSet a (a * b)` with
`translatedProductSet a b`. -/
theorem hindmanQuotientSet_mul_eq (a b : ℕ+) :
    hindmanQuotientSet a (a * b) ⟨(b : ℕ), rfl⟩ = translatedProductSet a b := by
  rw [hindmanQuotientSet_eq_translatedProductSet]
  refine congrArg (translatedProductSet a) (PNat.eq ?_)
  change ((a * b : ℕ+) : ℕ) / (a : ℕ) = (b : ℕ)
  rw [PNat.mul_coe]
  exact Nat.mul_div_cancel_left (b : ℕ) a.pos

/-- The family of all Hindman quotient configurations `{x, y, x + y, y / x}` in `ℕ+`
with `x ∣ y`. -/
def hindmanQuotientFamily : Set (Set ℕ+) :=
  {F : Set ℕ+ | ∃ (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)), F = hindmanQuotientSet x y hdiv}

/-- Definitional unfolding of `hindmanQuotientFamily`. -/
theorem hindmanQuotientFamily_def :
    hindmanQuotientFamily =
      {F : Set ℕ+ | ∃ (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)), F = hindmanQuotientSet x y hdiv} :=
  by rfl

/-- Membership characterization for `hindmanQuotientFamily`. -/
theorem mem_hindmanQuotientFamily_iff {F : Set ℕ+} :
    F ∈ hindmanQuotientFamily ↔
      ∃ (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)), F = hindmanQuotientSet x y hdiv := by rfl

/-- The Hindman quotient family coincides with the translated product family. -/
theorem hindmanQuotientFamily_eq_translatedProductFamily :
    hindmanQuotientFamily = translatedProductFamily := by
  ext F
  rw [mem_hindmanQuotientFamily_iff, mem_translatedProductFamily_iff]
  constructor
  · rintro ⟨x, y, hdiv, rfl⟩
    exact ⟨x, Nat.toPNat ((y : ℕ) / (x : ℕ)) (Nat.div_pos (Nat.le_of_dvd y.pos hdiv) x.pos),
      hindmanQuotientSet_eq_translatedProductSet hdiv⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, a * b, ⟨(b : ℕ), rfl⟩, (hindmanQuotientSet_mul_eq a b).symm⟩

/-- The three-element configuration `{a, b, a * (b + 1)}` appearing in Sahasrabudhe's conjecture. -/
def sahasrabudheTripleSet (a b : ℕ+) : Set ℕ+ :=
  {a, b, a * (b + 1)}

/-- Definitional unfolding of `sahasrabudheTripleSet`. -/
theorem sahasrabudheTripleSet_def (a b : ℕ+) :
    sahasrabudheTripleSet a b = {a, b, a * (b + 1)} := by rfl

@[simp, grind =] theorem mem_sahasrabudheTripleSet_iff {a b x : ℕ+} :
    x ∈ sahasrabudheTripleSet a b ↔ x = a ∨ x = b ∨ x = a * (b + 1) := by
  simp only [sahasrabudheTripleSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every Sahasrabudhe triple `{a, b, a * (b + 1)}` is contained in the translated product set
`{a, b, a * b, a * (b + 1)}`. -/
theorem sahasrabudheTripleSet_subset_translatedProductSet (a b : ℕ+) :
    sahasrabudheTripleSet a b ⊆ translatedProductSet a b := by
  intro x hx
  rcases mem_sahasrabudheTripleSet_iff.mp hx with rfl | rfl | rfl <;> simp

/-- A Sahasrabudhe triple `{a, b, a * (b + 1)}` is monochromatic under `c` if and only if all three
elements receive the same color. -/
theorem isMonochromatic_sahasrabudheTripleSet_iff {κ : Type*} {c : ℕ+ → κ} {a b : ℕ+} :
    IsMonochromatic c (sahasrabudheTripleSet a b) ↔
      ∃ col : κ, c a = col ∧ c b = col ∧ c (a * (b + 1)) = col := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨col, hcol a (by simp), hcol b (by simp), hcol (a * (b + 1)) (by simp)⟩
  · rintro ⟨col, ha, hb, hab⟩
    refine ⟨col, fun x hx ↦ ?_⟩
    rcases mem_sahasrabudheTripleSet_iff.mp hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hab

/-- The family of all Sahasrabudhe triples `{a, b, a * (b + 1)}` in `ℕ+`. -/
def sahasrabudheFamily : Set (Set ℕ+) :=
  {F : Set ℕ+ | ∃ a b : ℕ+, F = sahasrabudheTripleSet a b}

/-- Definitional unfolding of `sahasrabudheFamily`. -/
theorem sahasrabudheFamily_def :
    sahasrabudheFamily = {F : Set ℕ+ | ∃ a b : ℕ+, F = sahasrabudheTripleSet a b} := by rfl

/-- Membership characterization for `sahasrabudheFamily`. -/
theorem mem_sahasrabudheFamily_iff {F : Set ℕ+} :
    F ∈ sahasrabudheFamily ↔ ∃ a b : ℕ+, F = sahasrabudheTripleSet a b := by rfl

/-- Sahasrabudhe's 2017 conjecture (Question 31 in *Exponential patterns in arithmetic Ramsey
theory*, Acta Arith. 182 (2017)): there exists a finite coloring of the positive integers avoiding
every monochromatic configuration `{a, b, a * (b + 1)}`. -/
def SahasrabudheConjecture : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (c : ℕ+ → κ),
    ∀ a b : ℕ+, ¬ IsMonochromatic c (sahasrabudheTripleSet a b)

/-- Equivalence characterization of `SahasrabudheConjecture`. -/
theorem sahasrabudheConjecture_iff :
    SahasrabudheConjecture ↔
      ∃ (κ : Type) (_ : Finite κ) (c : ℕ+ → κ),
        ∀ a b : ℕ+, ¬ IsMonochromatic c (sahasrabudheTripleSet a b) := by rfl

/-- Sahasrabudhe's conjecture is equivalent to the failure of weak partition regularity of
`sahasrabudheFamily`. -/
theorem sahasrabudheConjecture_iff_not_isWeaklyPartitionRegular :
    SahasrabudheConjecture ↔ ¬ IsWeaklyPartitionRegular sahasrabudheFamily := by
  simp only [sahasrabudheConjecture_iff, isWeaklyPartitionRegular_iff,
    mem_sahasrabudheFamily_iff, not_forall, not_exists, not_and]
  constructor
  · rintro ⟨κ, hfin, c, hc⟩
    refine ⟨κ, hfin, c, fun F hF ↦ ?_⟩
    rcases hF with ⟨a, b, rfl⟩
    exact hc a b
  · rintro ⟨κ, hfin, c, hc⟩
    exact ⟨κ, hfin, c, fun a b ↦ hc (sahasrabudheTripleSet a b) ⟨a, b, rfl⟩⟩

end Configurations

/-! ### 3. Bridges to canonical `IP`-set and translate carriers (Definition 1) -/

section CarrierBridges

/-- In `ℕ+`, the canonical additive translate `Set.leftAddPreimageSet y A` agrees with the
paper's `-y + A = {n : ℕ+ | n + y ∈ A}`. -/
theorem leftAddPreimageSet_eq_add_right_pnat (y : ℕ+) (A : Set ℕ+) :
    Set.leftAddPreimageSet y A = {n : ℕ+ | n + y ∈ A} := by
  ext n
  simp only [Set.mem_leftAddPreimageSet_iff, Set.mem_ofPred_eq, add_comm]

/-- In `ℕ+`, the canonical multiplicative preimage `Set.leftPreimageSet y A` agrees with the
paper's `y⁻¹ A = {n : ℕ+ | n * y ∈ A}`. -/
theorem leftPreimageSet_eq_mul_right_pnat (y : ℕ+) (A : Set ℕ+) :
    Set.leftPreimageSet y A = {n : ℕ+ | n * y ∈ A} := by
  ext n
  simp only [Set.mem_leftPreimageSet_iff, Set.mem_ofPred_eq, mul_comm]

/-- Characterization of `Set.IsIPSet` on `ℕ+` via nonempty finite sums of a sequence. -/
theorem isIPSet_pnat_iff_exists_finsetSum {A : Set ℕ+} :
    A.IsIPSet ↔
      ∃ x : Stream' ℕ+, ∀ H : Finset ℕ, H.Nonempty →
        ∀ s : ℕ+, ∑ t ∈ H, (x.get t : ℕ) = (s : ℕ) → s ∈ A := by
  rw [Set.isIPSet_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun H hH s hs ↦ hx s (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH, hs⟩)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun s hs ↦ ?_⟩
    obtain ⟨H, hH, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    exact hx H hH s hsum

/-- Characterization of `Set.IsIPrSet` on `ℕ+` via nonempty finite sums of a length-`R` tuple. -/
theorem isIPrSet_pnat_iff_exists_finsetSum {R : ℕ} {A : Set ℕ+} :
    A.IsIPrSet R ↔
      ∃ x : Fin R → ℕ+, ∀ H : Finset (Fin R), H.Nonempty →
        ∀ s : ℕ+, ∑ t ∈ H, (x t : ℕ) = (s : ℕ) → s ∈ A := by
  rw [Set.isIPrSet_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun H hH s hs ↦ hx s (Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H, hH, hs⟩)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun s hs ↦ ?_⟩
    obtain ⟨H, hH, hsum⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hs
    exact hx H hH s hsum

end CarrierBridges

end Papers.arxiv_2412_17868
