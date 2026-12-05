module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.Defs

/-!
# Systemic, Positive, Negative, and Shift Permutations on `ℚ ×ₗ ℤ`

Defines verticals, vertical-mapping and systemic permutations on `ℚ ×ₗ ℤ`, the initiation
homomorphism `initHom : systemicSubgroup →* Equiv.Perm ℚ`, positive and negative permutations,
shifts, vertical shifts, and the subgroup hierarchy linking them.

## Main declarations

- `vertical`, `IsVerticalMap`, `IsSystemic`, `systemicSubgroup`: vertical preservation and
  intended systemic property (fixing the vertical-monotonicity omission in `main.tex:237`).
- `initFun`, `initPerm`, `initHom`, `initSubgroup`: initiation map to `Equiv.Perm ℚ`.
- `IsPositive`, `IsNegative`, `IsShift`, `IsVerticalShift`, `positiveSubgroup`,
  `posOrNegSubgroup`, `shiftSubgroup`, `verticalShiftSubgroup`: systemic subgroup hierarchy.

## Source correspondence

- `main.tex:235-242`: systemic, positive, negative, shift, vertical-shift permutations, initiation.

## Formalization Notes

- `main.tex:237` defines systemic maps purely as vertical-preserving (`IsVerticalMap`), omitting
  order-preservation/reversal on each vertical; `IsSystemic` encodes the intended definition
  confirmed by `main.tex:265` and `main.tex:573`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_18181

open Set

section SystemicPermutations

/-- The vertical fiber `{x : ℚ ×ₗ ℤ | qzFst x = a}` over `a : ℚ`. -/
def vertical (a : ℚ) : Set (ℚ ×ₗ ℤ) := { x | qzFst x = a }

@[simp] theorem mem_vertical_iff {a : ℚ} {x : ℚ ×ₗ ℤ} :
    x ∈ vertical a ↔ qzFst x = a := Iff.rfl

/-- Literal `main.tex:237` vertical-mapping property: each vertical's image is a vertical. -/
def IsVerticalMap (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  ∀ a : ℚ, ∃ b : ℚ, g '' vertical a = vertical b

/-- Intended systemic permutation property (`main.tex:265, 573`): `g` maps each vertical onto a
vertical while either preserving or reversing the vertical integer order. -/
def IsSystemic (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  ∀ a : ℚ, ∃ b : ℚ, g '' vertical a = vertical b ∧
    ((∀ z₁ z₂ : ℤ, z₁ < z₂ → g (qzMk a z₁) < g (qzMk a z₂)) ∨
      (∀ z₁ z₂ : ℤ, z₁ < z₂ → g (qzMk a z₂) < g (qzMk a z₁)))

/-- Every systemic permutation maps verticals to verticals. -/
theorem IsSystemic.isVerticalMap {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsSystemic g) :
    IsVerticalMap g := fun a ↦ let ⟨b, hb, _⟩ := hg a; ⟨b, hb⟩

/-- The rational map initiated by a permutation on `ℚ ×ₗ ℤ`. -/
def initFun (g : Equiv.Perm (ℚ ×ₗ ℤ)) (a : ℚ) : ℚ := qzFst (g (qzMk a 0))

@[simp] theorem initFun_apply (g : Equiv.Perm (ℚ ×ₗ ℤ)) (a : ℚ) :
    initFun g a = qzFst (g (qzMk a 0)) := by rw [initFun]

/-- The identity permutation on `ℚ ×ₗ ℤ` initiates the identity on `ℚ`. -/
theorem initFun_one (a : ℚ) : initFun 1 a = a := by
  rw [initFun_apply]
  exact qzFst_qzMk a 0

/-- A vertical-mapping permutation maps every `(a, z)` to vertical `initFun g a`. -/
theorem IsVerticalMap.qzFst_apply {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g)
    (a : ℚ) (z : ℤ) : qzFst (g (qzMk a z)) = initFun g a := by
  obtain ⟨b, hb⟩ := hg a
  have h0 : g (qzMk a 0) ∈ vertical b := by
    rw [← hb]; exact ⟨qzMk a 0, mem_vertical_iff.mpr (qzFst_qzMk a 0), rfl⟩
  have hz : g (qzMk a z) ∈ vertical b := by
    rw [← hb]; exact ⟨qzMk a z, mem_vertical_iff.mpr (qzFst_qzMk a z), rfl⟩
  rw [mem_vertical_iff] at h0 hz
  rw [initFun_apply, h0, hz]

/-- The inverse of a vertical-mapping permutation is vertical-mapping. -/
theorem IsVerticalMap.inv {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g) :
    IsVerticalMap g⁻¹ := by
  intro b
  have hsurj : ∃ a : ℚ, initFun g a = b := by
    obtain ⟨a, ha⟩ := hg (qzFst (g⁻¹ (qzMk b 0)))
    have hmem : qzMk b 0 ∈ g '' vertical (qzFst (g⁻¹ (qzMk b 0))) :=
      ⟨g⁻¹ (qzMk b 0), mem_vertical_iff.mpr rfl, g.apply_symm_apply _⟩
    rw [ha, mem_vertical_iff, qzFst_qzMk] at hmem
    refine ⟨qzFst (g⁻¹ (qzMk b 0)), ?_⟩
    have hmem0 : g (qzMk (qzFst (g⁻¹ (qzMk b 0))) 0) ∈ vertical a := by
      rw [← ha]; exact ⟨qzMk _ 0, mem_vertical_iff.mpr (qzFst_qzMk _ 0), rfl⟩
    rw [mem_vertical_iff] at hmem0
    rw [initFun_apply, hmem0, hmem]
  obtain ⟨a, rfl⟩ := hsurj
  obtain ⟨b', hb'⟩ := hg a
  have h0 : g (qzMk a 0) ∈ vertical b' := by
    rw [← hb']; exact ⟨qzMk a 0, mem_vertical_iff.mpr (qzFst_qzMk a 0), rfl⟩
  rw [mem_vertical_iff] at h0
  have hbeq : initFun g a = b' := by rw [initFun_apply, h0]
  have hb'' : g '' vertical a = vertical (initFun g a) := by rwa [hbeq]
  refine ⟨a, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hb''] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    rwa [← hwy, Equiv.Perm.inv_def, g.symm_apply_apply]
  · intro hx
    refine ⟨g x, ?_, g.symm_apply_apply x⟩
    rw [← hb'']
    exact ⟨x, hx, rfl⟩

/-- Product of vertical-mapping permutations is vertical-mapping. -/
theorem IsVerticalMap.mul {g₁ g₂ : Equiv.Perm (ℚ ×ₗ ℤ)}
    (h₁ : IsVerticalMap g₁) (h₂ : IsVerticalMap g₂) : IsVerticalMap (g₁ * g₂) := by
  intro a
  obtain ⟨b, hb⟩ := h₂ a
  obtain ⟨c, hc⟩ := h₁ b
  refine ⟨c, ?_⟩
  change (g₁ ∘ g₂) '' vertical a = vertical c
  rw [Set.image_comp, hb, hc]

/-- Initiation respects multiplication of vertical-mapping permutations. -/
theorem IsVerticalMap.initFun_mul {g₁ g₂ : Equiv.Perm (ℚ ×ₗ ℤ)}
    (h₁ : IsVerticalMap g₁) (h₂ : IsVerticalMap g₂) (a : ℚ) :
    initFun (g₁ * g₂) a = initFun g₁ (initFun g₂ a) := by
  change qzFst (g₁ (g₂ (qzMk a 0))) = _
  rw [← qzMk_eta (g₂ (qzMk a 0)), h₂.qzFst_apply a 0, h₁.qzFst_apply]

/-- The subgroup of systemic permutations on `ℚ ×ₗ ℤ`. -/
def systemicSubgroup : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | IsSystemic g }
  one_mem' a := ⟨a, Set.image_id _, Or.inl fun z₁ z₂ h ↦ by simpa using h⟩
  mul_mem' {g₁ g₂} h₁ h₂ a := by
    obtain ⟨b, hb, hord₂⟩ := h₂ a
    obtain ⟨c, hc, hord₁⟩ := h₁ b
    have h0₂ : qzFst (g₂ (qzMk a 0)) = b := by
      have hm : g₂ (qzMk a 0) ∈ vertical b := by
        rw [← hb]; exact ⟨qzMk a 0, mem_vertical_iff.mpr (qzFst_qzMk a 0), rfl⟩
      exact mem_vertical_iff.mp hm
    have hfst : ∀ z : ℤ, qzFst (g₂ (qzMk a z)) = b := fun z ↦ by
      rw [h₂.isVerticalMap.qzFst_apply, initFun_apply, h0₂]
    refine ⟨c, ?_, ?_⟩
    · change (g₁ ∘ g₂) '' vertical a = vertical c
      rw [Set.image_comp, hb, hc]
    · have h2_lt : ∀ z₁ z₂ : ℤ, g₂ (qzMk a z₁) < g₂ (qzMk a z₂) ↔
          qzSnd (g₂ (qzMk a z₁)) < qzSnd (g₂ (qzMk a z₂)) := fun z₁ z₂ ↦ by
        rw [qz_lt_iff, hfst z₁, hfst z₂]
        simp
      have hq : ∀ z : ℤ, g₂ (qzMk a z) = qzMk b (qzSnd (g₂ (qzMk a z))) := fun z ↦ by
        rw [← hfst z, qzMk_eta]
      rcases hord₂ with h2p | h2n <;> rcases hord₁ with h1p | h1n
      · refine Or.inl fun z₁ z₂ hz ↦ ?_
        change g₁ (g₂ (qzMk a z₁)) < g₁ (g₂ (qzMk a z₂))
        rw [hq z₁, hq z₂]
        exact h1p _ _ ((h2_lt z₁ z₂).mp (h2p z₁ z₂ hz))
      · refine Or.inr fun z₁ z₂ hz ↦ ?_
        change g₁ (g₂ (qzMk a z₂)) < g₁ (g₂ (qzMk a z₁))
        rw [hq z₁, hq z₂]
        exact h1n _ _ ((h2_lt z₁ z₂).mp (h2p z₁ z₂ hz))
      · refine Or.inr fun z₁ z₂ hz ↦ ?_
        change g₁ (g₂ (qzMk a z₂)) < g₁ (g₂ (qzMk a z₁))
        rw [hq z₁, hq z₂]
        exact h1p _ _ ((h2_lt z₂ z₁).mp (h2n z₁ z₂ hz))
      · refine Or.inl fun z₁ z₂ hz ↦ ?_
        change g₁ (g₂ (qzMk a z₁)) < g₁ (g₂ (qzMk a z₂))
        rw [hq z₁, hq z₂]
        exact h1n _ _ ((h2_lt z₂ z₁).mp (h2n z₁ z₂ hz))
  inv_mem' {g} hg b := by
    obtain ⟨a, ha⟩ := hg.isVerticalMap.inv b
    have h0a : ∀ z : ℤ, qzFst (g⁻¹ (qzMk b z)) = a := fun z ↦ by
      have hm : g⁻¹ (qzMk b z) ∈ vertical a := by
        rw [← ha]; exact ⟨qzMk b z, mem_vertical_iff.mpr (qzFst_qzMk b z), rfl⟩
      exact mem_vertical_iff.mp hm
    obtain ⟨b', hb', hord⟩ := hg a
    have hb_eq : b' = b := by
      have hm : qzMk b 0 ∈ g '' vertical a := by
        refine ⟨g⁻¹ (qzMk b 0), ?_, g.apply_symm_apply _⟩
        rw [mem_vertical_iff, h0a 0]
      rw [hb', mem_vertical_iff, qzFst_qzMk] at hm
      exact hm.symm
    refine ⟨a, ha, ?_⟩
    rcases hord with hp | hn
    · refine Or.inl fun z₁ z₂ hz ↦ ?_
      have hi₁ := h0a z₁
      have hi₂ := h0a z₂
      rw [qz_lt_iff, hi₁, hi₂]
      simp only [lt_self_iff_false, true_and, false_or]
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hgt | heq
      · have hg_lt := hp _ _ hgt
        have hg1 : qzMk a (qzSnd (g⁻¹ (qzMk b z₁))) = g⁻¹ (qzMk b z₁) := by rw [← hi₁, qzMk_eta]
        have hg2 : qzMk a (qzSnd (g⁻¹ (qzMk b z₂))) = g⁻¹ (qzMk b z₂) := by rw [← hi₂, qzMk_eta]
        rw [hg1, hg2, Equiv.Perm.inv_def, g.apply_symm_apply, g.apply_symm_apply,
          qzMk_lt_iff] at hg_lt
        rcases hg_lt with hlt | ⟨_, hzt⟩
        · exact lt_irrefl b hlt
        · omega
      · have heq' : g⁻¹ (qzMk b z₁) = g⁻¹ (qzMk b z₂) := by
          rw [← qzMk_eta (g⁻¹ (qzMk b z₁)), ← qzMk_eta (g⁻¹ (qzMk b z₂)), hi₁, hi₂, heq]
        have hz' := g⁻¹.injective heq'
        rw [qzMk_inj] at hz'
        omega
    · refine Or.inr fun z₁ z₂ hz ↦ ?_
      have hi₁ := h0a z₁
      have hi₂ := h0a z₂
      rw [qz_lt_iff, hi₂, hi₁]
      simp only [lt_self_iff_false, true_and, false_or]
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hgt | heq
      · have hg_lt := hn _ _ hgt
        have hg1 : qzMk a (qzSnd (g⁻¹ (qzMk b z₁))) = g⁻¹ (qzMk b z₁) := by rw [← hi₁, qzMk_eta]
        have hg2 : qzMk a (qzSnd (g⁻¹ (qzMk b z₂))) = g⁻¹ (qzMk b z₂) := by rw [← hi₂, qzMk_eta]
        rw [hg1, hg2, Equiv.Perm.inv_def, g.apply_symm_apply, g.apply_symm_apply,
          qzMk_lt_iff] at hg_lt
        rcases hg_lt with hlt | ⟨_, hzt⟩
        · exact lt_irrefl b hlt
        · omega
      · have heq' : g⁻¹ (qzMk b z₂) = g⁻¹ (qzMk b z₁) := by
          rw [← qzMk_eta (g⁻¹ (qzMk b z₂)), ← qzMk_eta (g⁻¹ (qzMk b z₁)), hi₂, hi₁, heq]
        have hz' := g⁻¹.injective heq'
        rw [qzMk_inj] at hz'
        omega

@[simp] theorem mem_systemicSubgroup_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ systemicSubgroup ↔ IsSystemic g := by
  rw [systemicSubgroup]; rfl

/-- Bundle a vertical-mapping permutation's initiated action on `ℚ` as `Equiv.Perm ℚ`. -/
def initPerm {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g) : Equiv.Perm ℚ where
  toFun := initFun g
  invFun := initFun g⁻¹
  left_inv a := by rw [← hg.inv.initFun_mul hg a, inv_mul_cancel, initFun_one]
  right_inv a := by rw [← hg.initFun_mul hg.inv a, mul_inv_cancel, initFun_one]

@[simp] theorem initPerm_apply {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g) (a : ℚ) :
    initPerm hg a = initFun g a := by rw [initPerm]; rfl

/-- The initiation group homomorphism `initHom : systemicSubgroup →* Equiv.Perm ℚ`. -/
def initHom : systemicSubgroup →* Equiv.Perm ℚ where
  toFun g := initPerm g.2.isVerticalMap
  map_one' := by ext a; simp [initPerm_apply]
  map_mul' g₁ g₂ := by
    ext a
    exact g₁.2.isVerticalMap.initFun_mul g₂.2.isVerticalMap a

@[simp] theorem initHom_apply (g : systemicSubgroup) (a : ℚ) :
    initHom g a = initFun g.1 a := by rw [initHom]; rfl

/-- Image subgroup of `H` intersected with `systemicSubgroup` under initiation. -/
def initSubgroup (H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))) : Subgroup (Equiv.Perm ℚ) :=
  (H.comap systemicSubgroup.subtype).map initHom

@[simp] theorem mem_initSubgroup_iff {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    {π : Equiv.Perm ℚ} :
    π ∈ initSubgroup H ↔ ∃ g : systemicSubgroup, g.1 ∈ H ∧ initHom g = π := by
  rw [initSubgroup, Subgroup.mem_map]
  exact exists_congr fun g ↦ and_congr_left' Subgroup.mem_comap

/-- Monotonicity of `initSubgroup`. -/
theorem initSubgroup_mono {H₁ H₂ : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))} (h : H₁ ≤ H₂) :
    initSubgroup H₁ ≤ initSubgroup H₂ := by
  intro π hπ
  rw [mem_initSubgroup_iff] at hπ ⊢
  rcases hπ with ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

/-- A systemic permutation is *positive* if it preserves the order on every vertical. -/
def IsPositive (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  IsSystemic g ∧ ∀ a : ℚ, ∀ z₁ z₂ : ℤ, z₁ < z₂ → g (qzMk a z₁) < g (qzMk a z₂)

/-- A systemic permutation is *negative* if it reverses the order on every vertical. -/
def IsNegative (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  IsSystemic g ∧ ∀ a : ℚ, ∀ z₁ z₂ : ℤ, z₁ < z₂ → g (qzMk a z₂) < g (qzMk a z₁)

/-- A *shift* is a positive permutation initiating an increasing permutation of `ℚ`. -/
def IsShift (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  IsPositive g ∧ StrictMono (initFun g)

/-- A *vertical shift* is a positive permutation initiating the identity on `ℚ`. -/
def IsVerticalShift (g : Equiv.Perm (ℚ ×ₗ ℤ)) : Prop :=
  IsPositive g ∧ ∀ a : ℚ, initFun g a = a

private theorem isPositive_one : IsPositive (1 : Equiv.Perm (ℚ ×ₗ ℤ)) :=
  ⟨systemicSubgroup.one_mem', fun _ _ _ hz ↦ qzMk_lt_iff.mpr (Or.inr ⟨rfl, hz⟩)⟩

private theorem isPositive_mul {g₁ g₂ : Equiv.Perm (ℚ ×ₗ ℤ)}
    (h₁ : IsPositive g₁) (h₂ : IsPositive g₂) : IsPositive (g₁ * g₂) := by
  refine ⟨systemicSubgroup.mul_mem h₁.1 h₂.1, fun a z₁ z₂ hz ↦ ?_⟩
  have hlt := h₂.2 a z₁ z₂ hz
  have hf1 : qzFst (g₂ (qzMk a z₁)) = initFun g₂ a := h₂.1.isVerticalMap.qzFst_apply a z₁
  have hf2 : qzFst (g₂ (qzMk a z₂)) = initFun g₂ a := h₂.1.isVerticalMap.qzFst_apply a z₂
  rw [qz_lt_iff, hf1, hf2] at hlt
  rcases hlt with hbad | ⟨_, hzs⟩
  · exact absurd hbad (lt_irrefl _)
  · change g₁ (g₂ (qzMk a z₁)) < g₁ (g₂ (qzMk a z₂))
    have hq1 : g₂ (qzMk a z₁) = qzMk (initFun g₂ a) (qzSnd (g₂ (qzMk a z₁))) := by
      rw [← hf1, qzMk_eta]
    have hq2 : g₂ (qzMk a z₂) = qzMk (initFun g₂ a) (qzSnd (g₂ (qzMk a z₂))) := by
      rw [← hf2, qzMk_eta]
    rw [hq1, hq2]
    exact h₁.2 _ _ _ hzs

private theorem isPositive_inv {g : Equiv.Perm (ℚ ×ₗ ℤ)} (h : IsPositive g) :
    IsPositive g⁻¹ := by
  refine ⟨systemicSubgroup.inv_mem h.1, fun b z₁ z₂ hz ↦ ?_⟩
  have hfst : ∀ z, qzFst (g⁻¹ (qzMk b z)) = initFun g⁻¹ b :=
    h.1.isVerticalMap.inv.qzFst_apply b
  rw [qz_lt_iff, hfst z₁, hfst z₂]
  simp only [lt_self_iff_false, true_and, false_or]
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hgt | heq
  · have hlt := h.2 (initFun g⁻¹ b) _ _ hgt
    have hq1 : qzMk (initFun g⁻¹ b) (qzSnd (g⁻¹ (qzMk b z₁))) = g⁻¹ (qzMk b z₁) := by
      rw [← hfst z₁, qzMk_eta]
    have hq2 : qzMk (initFun g⁻¹ b) (qzSnd (g⁻¹ (qzMk b z₂))) = g⁻¹ (qzMk b z₂) := by
      rw [← hfst z₂, qzMk_eta]
    rw [hq1, hq2, Equiv.Perm.inv_def, g.apply_symm_apply, g.apply_symm_apply, qzMk_lt_iff] at hlt
    rcases hlt with hbad | ⟨_, hbad2⟩
    · exact lt_irrefl b hbad
    · omega
  · have hEq : g⁻¹ (qzMk b z₁) = g⁻¹ (qzMk b z₂) := by
      rw [← qzMk_eta (g⁻¹ (qzMk b z₁)), ← qzMk_eta (g⁻¹ (qzMk b z₂)), hfst z₁, hfst z₂, heq]
    have := g⁻¹.injective hEq
    rw [qzMk_inj] at this
    omega

/-- The group of all positive permutations of `ℚ ×ₗ ℤ`. -/
def positiveSubgroup : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | IsPositive g }
  one_mem' := isPositive_one
  mul_mem' := isPositive_mul
  inv_mem' := isPositive_inv

@[simp] theorem mem_positiveSubgroup_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ positiveSubgroup ↔ IsPositive g := by
  rw [positiveSubgroup]; rfl

private theorem isPosOrNeg_mul {g₁ g₂ : Equiv.Perm (ℚ ×ₗ ℤ)}
    (h₁ : IsPositive g₁ ∨ IsNegative g₁) (h₂ : IsPositive g₂ ∨ IsNegative g₂) :
    IsPositive (g₁ * g₂) ∨ IsNegative (g₁ * g₂) := by
  have hsys : IsSystemic (g₁ * g₂) := by
    rcases h₁ with hp₁ | hn₁ <;> rcases h₂ with hp₂ | hn₂
    · exact systemicSubgroup.mul_mem hp₁.1 hp₂.1
    · exact systemicSubgroup.mul_mem hp₁.1 hn₂.1
    · exact systemicSubgroup.mul_mem hn₁.1 hp₂.1
    · exact systemicSubgroup.mul_mem hn₁.1 hn₂.1
  have step : ∀ {x y : Equiv.Perm (ℚ ×ₗ ℤ)} (hy : IsSystemic y)
      {a : ℚ} {z₁ z₂ : ℤ},
      (y (qzMk a z₁) < y (qzMk a z₂) →
        ((∀ c w₁ w₂, w₁ < w₂ → x (qzMk c w₁) < x (qzMk c w₂)) →
          (x * y) (qzMk a z₁) < (x * y) (qzMk a z₂)) ∧
        ((∀ c w₁ w₂, w₁ < w₂ → x (qzMk c w₂) < x (qzMk c w₁)) →
          (x * y) (qzMk a z₂) < (x * y) (qzMk a z₁))) := by
    intro x y hy a z₁ z₂ hy_lt
    have hf1 := hy.isVerticalMap.qzFst_apply a z₁
    have hf2 := hy.isVerticalMap.qzFst_apply a z₂
    rw [qz_lt_iff, hf1, hf2] at hy_lt
    rcases hy_lt with hbad | ⟨_, hzs⟩
    · exact absurd hbad (lt_irrefl _)
    · have hq1 : y (qzMk a z₁) = qzMk (initFun y a) (qzSnd (y (qzMk a z₁))) := by
        rw [← hf1, qzMk_eta]
      have hq2 : y (qzMk a z₂) = qzMk (initFun y a) (qzSnd (y (qzMk a z₂))) := by
        rw [← hf2, qzMk_eta]
      refine ⟨fun hxp ↦ ?_, fun hxn ↦ ?_⟩
      · change x (y (qzMk a z₁)) < x (y (qzMk a z₂))
        rw [hq1, hq2]
        exact hxp _ _ _ hzs
      · change x (y (qzMk a z₂)) < x (y (qzMk a z₁))
        rw [hq1, hq2]
        exact hxn _ _ _ hzs
  rcases h₁ with hp₁ | hn₁ <;> rcases h₂ with hp₂ | hn₂
  · exact Or.inl (isPositive_mul hp₁ hp₂)
  · exact Or.inr ⟨hsys, fun a z₁ z₂ hz ↦ (step hn₂.1 (hn₂.2 a z₁ z₂ hz)).1 hp₁.2⟩
  · exact Or.inr ⟨hsys, fun a z₁ z₂ hz ↦ (step hp₂.1 (hp₂.2 a z₁ z₂ hz)).2 hn₁.2⟩
  · exact Or.inl ⟨hsys, fun a z₁ z₂ hz ↦ (step hn₂.1 (hn₂.2 a z₁ z₂ hz)).2 hn₁.2⟩

private theorem isNegative_inv {g : Equiv.Perm (ℚ ×ₗ ℤ)} (h : IsNegative g) :
    IsNegative g⁻¹ := by
  refine ⟨systemicSubgroup.inv_mem h.1, fun b z₁ z₂ hz ↦ ?_⟩
  have hfst : ∀ z, qzFst (g⁻¹ (qzMk b z)) = initFun g⁻¹ b :=
    h.1.isVerticalMap.inv.qzFst_apply b
  rw [qz_lt_iff, hfst z₂, hfst z₁]
  simp only [lt_self_iff_false, true_and, false_or]
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hgt | heq
  · have hlt := h.2 (initFun g⁻¹ b) _ _ hgt
    have hq1 : qzMk (initFun g⁻¹ b) (qzSnd (g⁻¹ (qzMk b z₁))) = g⁻¹ (qzMk b z₁) := by
      rw [← hfst z₁, qzMk_eta]
    have hq2 : qzMk (initFun g⁻¹ b) (qzSnd (g⁻¹ (qzMk b z₂))) = g⁻¹ (qzMk b z₂) := by
      rw [← hfst z₂, qzMk_eta]
    rw [hq1, hq2, Equiv.Perm.inv_def, g.apply_symm_apply, g.apply_symm_apply, qzMk_lt_iff] at hlt
    rcases hlt with hbad | ⟨_, hbad2⟩
    · exact lt_irrefl b hbad
    · omega
  · have hEq : g⁻¹ (qzMk b z₁) = g⁻¹ (qzMk b z₂) := by
      rw [← qzMk_eta (g⁻¹ (qzMk b z₁)), ← qzMk_eta (g⁻¹ (qzMk b z₂)), hfst z₁, hfst z₂, heq]
    have := g⁻¹.injective hEq
    rw [qzMk_inj] at this
    omega

/-- The group of all positive or negative permutations of `ℚ ×ₗ ℤ`. -/
def posOrNegSubgroup : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | IsPositive g ∨ IsNegative g }
  one_mem' := Or.inl isPositive_one
  mul_mem' := isPosOrNeg_mul
  inv_mem' hg := hg.elim (fun hp ↦ Or.inl (isPositive_inv hp))
    (fun hn ↦ Or.inr (isNegative_inv hn))

@[simp] theorem mem_posOrNegSubgroup_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ posOrNegSubgroup ↔ IsPositive g ∨ IsNegative g := by
  rw [posOrNegSubgroup]; rfl

/-- The group of all shifts on `ℚ ×ₗ ℤ`. -/
def shiftSubgroup : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | IsShift g }
  one_mem' := ⟨isPositive_one, fun a b hab ↦ by simpa [initFun_one] using hab⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨isPositive_mul h₁.1 h₂.1, fun a b hab ↦ ?_⟩
    rw [h₁.1.1.isVerticalMap.initFun_mul h₂.1.1.isVerticalMap a,
      h₁.1.1.isVerticalMap.initFun_mul h₂.1.1.isVerticalMap b]
    exact h₁.2 (h₂.2 hab)
  inv_mem' {g} h := by
    refine ⟨isPositive_inv h.1, fun a b hab ↦ ?_⟩
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hgt | heq
    · have hlt := h.2 hgt
      change initFun g (initFun g⁻¹ b) < initFun g (initFun g⁻¹ a) at hlt
      rw [← h.1.1.isVerticalMap.initFun_mul h.1.1.isVerticalMap.inv b,
        ← h.1.1.isVerticalMap.initFun_mul h.1.1.isVerticalMap.inv a,
        mul_inv_cancel, initFun_one, initFun_one] at hlt
      exact absurd (hab.trans hlt) (lt_irrefl a)
    · have h1 := (initPerm h.1.1.isVerticalMap).symm.injective heq
      exact hab.ne h1.symm

@[simp] theorem mem_shiftSubgroup_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ shiftSubgroup ↔ IsShift g := by
  rw [shiftSubgroup]; rfl

/-- The group of all vertical shifts on `ℚ ×ₗ ℤ`. -/
def verticalShiftSubgroup : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | IsVerticalShift g }
  one_mem' := ⟨isPositive_one, fun _ ↦ initFun_one _⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨isPositive_mul h₁.1 h₂.1, fun a ↦ ?_⟩
    rw [h₁.1.1.isVerticalMap.initFun_mul h₂.1.1.isVerticalMap, h₂.2 a, h₁.2 a]
  inv_mem' {g} h := by
    refine ⟨isPositive_inv h.1, fun a ↦ ?_⟩
    have hinv := h.2 (initFun g⁻¹ a)
    rw [← h.1.1.isVerticalMap.initFun_mul h.1.1.isVerticalMap.inv,
      mul_inv_cancel, initFun_one] at hinv
    exact hinv.symm

@[simp] theorem mem_verticalShiftSubgroup_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ verticalShiftSubgroup ↔ IsVerticalShift g := by
  rw [verticalShiftSubgroup]; rfl

/-- `verticalShiftSubgroup ≤ shiftSubgroup`. -/
theorem verticalShiftSubgroup_le_shiftSubgroup : verticalShiftSubgroup ≤ shiftSubgroup := by
  intro _ hg
  have hv := mem_verticalShiftSubgroup_iff.mp hg
  exact mem_shiftSubgroup_iff.mpr ⟨hv.1, fun a b hab ↦ by rwa [hv.2 a, hv.2 b]⟩

/-- `shiftSubgroup ≤ positiveSubgroup`. -/
theorem shiftSubgroup_le_positiveSubgroup : shiftSubgroup ≤ positiveSubgroup := by
  intro _ hg
  exact mem_positiveSubgroup_iff.mpr (mem_shiftSubgroup_iff.mp hg).1

/-- `positiveSubgroup ≤ posOrNegSubgroup`. -/
theorem positiveSubgroup_le_posOrNegSubgroup : positiveSubgroup ≤ posOrNegSubgroup := by
  intro _ hg
  exact mem_posOrNegSubgroup_iff.mpr (Or.inl (mem_positiveSubgroup_iff.mp hg))

/-- `posOrNegSubgroup ≤ systemicSubgroup`. -/
theorem posOrNegSubgroup_le_systemicSubgroup : posOrNegSubgroup ≤ systemicSubgroup := by
  intro _ hg
  exact mem_systemicSubgroup_iff.mpr
    ((mem_posOrNegSubgroup_iff.mp hg).elim (fun h ↦ h.1) (fun h ↦ h.1))

end SystemicPermutations

end Papers.arxiv_2411_18181
