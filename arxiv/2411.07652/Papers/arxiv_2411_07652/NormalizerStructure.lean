module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.Preliminaries

/-!
# Normalizer Structure of Semiregular Left Translations on `ZMod 2 × G`

This module formalizes the structure of the normalizer `N_{Sym(ZMod 2 × G)}(\widehat{G}_L)` of
the semiregular left regular subgroup `haarLeftRegSubgroup G` (Section 2, Lemma 2.1 and
Remark 2.2 of Dobson and Robson, "On the BCI Problem", arXiv:2411.07652v1) together with the action
of `Equiv.Perm V` on `SimpleGraph V` and `Digraph V` and the inversion-swap automorphism
`haarInvSwap` on commutative groups, all under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

section NormalizerStructure

/-- Right-multiplication permutation `\bar{g}` on `ZMod 2 × G`, fixing `(0, x)` and mapping
`(1, x) ↦ (1, x * g⁻¹)`. -/
def haarRightUpper {G : Type*} [Group G] (g : G) : Equiv.Perm (ZMod 2 × G) where
  toFun p := if p.1 = 0 then p else (p.1, p.2 * g⁻¹)
  invFun p := if p.1 = 0 then p else (p.1, p.2 * g)
  left_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = 0
    · simp [h]
    · simp [h, mul_assoc]
  right_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = 0
    · simp [h]
    · simp [h, mul_assoc]

/-- Definitional unfolding of `haarRightUpper`. -/
lemma haarRightUpper_def {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    haarRightUpper g p = if p.1 = 0 then p else (p.1, p.2 * g⁻¹) := rfl

/-- Action of `haarRightUpper g` on `(0, x)`. -/
@[simp, grind =]
theorem haarRightUpper_apply_zero {G : Type*} [Group G] (g x : G) :
    haarRightUpper g (0, x) = (0, x) := by
  simp [haarRightUpper_def]

/-- Action of `haarRightUpper g` on `(1, x)`. -/
@[simp, grind =]
theorem haarRightUpper_apply_one {G : Type*} [Group G] (g x : G) :
    haarRightUpper g (1, x) = (1, x * g⁻¹) := by
  simp [haarRightUpper_def, one_ne_zero]

/-- Group homomorphism `G →* Equiv.Perm (ZMod 2 × G)` sending `g` to `haarRightUpper g`. -/
def haarRightUpperHom (G : Type*) [Group G] : G →* Equiv.Perm (ZMod 2 × G) where
  toFun := haarRightUpper
  map_one' := by
    ext ⟨i, x⟩
    · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi]
    · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi]
  map_mul' g h := by
    ext ⟨i, x⟩
    · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi]
    · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi, mul_assoc]

/-- Evaluation of `haarRightUpperHom G g`. -/
@[simp, grind =]
theorem haarRightUpperHom_apply {G : Type*} [Group G] (g : G) :
    haarRightUpperHom G g = haarRightUpper g := rfl

/-- Inverse of `haarRightUpper g`. -/
@[simp]
theorem haarRightUpper_inv {G : Type*} [Group G] (g : G) :
    (haarRightUpper g)⁻¹ = haarRightUpper g⁻¹ :=
  (map_inv (haarRightUpperHom G) g).symm

/-- Multiplication of `haarRightUpper`. -/
@[simp]
theorem haarRightUpper_mul {G : Type*} [Group G] (g h : G) :
    haarRightUpper (g * h) = haarRightUpper g * haarRightUpper h :=
  map_mul (haarRightUpperHom G) g h

/-- Identity of `haarRightUpper`. -/
@[simp]
theorem haarRightUpper_one {G : Type*} [Group G] :
    haarRightUpper (1 : G) = 1 :=
  map_one (haarRightUpperHom G)

/-- Injectivity of `haarRightUpperHom G`. -/
theorem haarRightUpperHom_injective (G : Type*) [Group G] :
    Function.Injective (haarRightUpperHom G) := by
  intro a b hab
  have h := Equiv.congr_fun hab (1, 1)
  simp only [haarRightUpperHom_apply, haarRightUpper_apply_one, one_mul, Prod.mk.injEq,
    true_and] at h
  exact inv_inj.mp h

/-- Right-multiplication permutation `\widetilde{g}` on `ZMod 2 × G`, mapping
`(0, x) ↦ (0, x * g⁻¹)` and fixing `(1, x)`. -/
def haarRightLower {G : Type*} [Group G] (g : G) : Equiv.Perm (ZMod 2 × G) where
  toFun p := if p.1 = 0 then (p.1, p.2 * g⁻¹) else p
  invFun p := if p.1 = 0 then (p.1, p.2 * g) else p
  left_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = 0
    · simp [h, mul_assoc]
    · simp [h]
  right_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = 0
    · simp [h, mul_assoc]
    · simp [h]

/-- Definitional unfolding of `haarRightLower`. -/
lemma haarRightLower_def {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    haarRightLower g p = if p.1 = 0 then (p.1, p.2 * g⁻¹) else p := rfl

/-- Action of `haarRightLower g` on `(0, x)`. -/
@[simp, grind =]
theorem haarRightLower_apply_zero {G : Type*} [Group G] (g x : G) :
    haarRightLower g (0, x) = (0, x * g⁻¹) := by
  simp [haarRightLower_def]

/-- Action of `haarRightLower g` on `(1, x)`. -/
@[simp, grind =]
theorem haarRightLower_apply_one {G : Type*} [Group G] (g x : G) :
    haarRightLower g (1, x) = (1, x) := by
  simp [haarRightLower_def, one_ne_zero]

/-- Group homomorphism `G →* Equiv.Perm (ZMod 2 × G)` sending `g` to `haarRightLower g`. -/
def haarRightLowerHom (G : Type*) [Group G] : G →* Equiv.Perm (ZMod 2 × G) where
  toFun := haarRightLower
  map_one' := by
    ext ⟨i, x⟩
    · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi]
    · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi]
  map_mul' g h := by
    ext ⟨i, x⟩
    · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi]
    · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi, mul_assoc]

/-- Evaluation of `haarRightLowerHom G g`. -/
@[simp, grind =]
theorem haarRightLowerHom_apply {G : Type*} [Group G] (g : G) :
    haarRightLowerHom G g = haarRightLower g := rfl

/-- Inverse of `haarRightLower g`. -/
@[simp]
theorem haarRightLower_inv {G : Type*} [Group G] (g : G) :
    (haarRightLower g)⁻¹ = haarRightLower g⁻¹ :=
  (map_inv (haarRightLowerHom G) g).symm

/-- Multiplication of `haarRightLower`. -/
@[simp]
theorem haarRightLower_mul {G : Type*} [Group G] (g h : G) :
    haarRightLower (g * h) = haarRightLower g * haarRightLower h :=
  map_mul (haarRightLowerHom G) g h

/-- Identity of `haarRightLower`. -/
@[simp]
theorem haarRightLower_one {G : Type*} [Group G] :
    haarRightLower (1 : G) = 1 :=
  map_one (haarRightLowerHom G)

/-- Injectivity of `haarRightLowerHom G`. -/
theorem haarRightLowerHom_injective (G : Type*) [Group G] :
    Function.Injective (haarRightLowerHom G) := by
  intro a b hab
  have h := Equiv.congr_fun hab (0, 1)
  simp only [haarRightLowerHom_apply, haarRightLower_apply_zero, one_mul, Prod.mk.injEq,
    true_and] at h
  exact inv_inj.mp h

private lemma zmod_two_add_one_add_one (i : ZMod 2) : i + 1 + 1 = i := by
  fin_cases i
  · change (0 : ZMod 2) + 1 + 1 = 0; decide
  · change (1 : ZMod 2) + 1 + 1 = 1; decide

/-- Bipartition-swapping involution `\tau : (i, x) ↦ (i + 1, x)` on `ZMod 2 × G`. -/
def haarSwap (G : Type*) : Equiv.Perm (ZMod 2 × G) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 + 1, p.2)
  left_inv := by
    rintro ⟨i, x⟩
    exact Prod.ext (zmod_two_add_one_add_one i) rfl
  right_inv := by
    rintro ⟨i, x⟩
    exact Prod.ext (zmod_two_add_one_add_one i) rfl

/-- Definitional unfolding of `haarSwap`. -/
lemma haarSwap_def (G : Type*) (p : ZMod 2 × G) :
    haarSwap G p = (p.1 + 1, p.2) := rfl

/-- Evaluation of `haarSwap G` on `(i, x)`. -/
@[simp, grind =]
theorem haarSwap_apply (G : Type*) (i : ZMod 2) (x : G) :
    haarSwap G (i, x) = (i + 1, x) := rfl

/-- `haarSwap G` is its own inverse. -/
@[simp]
theorem haarSwap_inv (G : Type*) : (haarSwap G)⁻¹ = haarSwap G := rfl

/-- `haarSwap G` multiplied by itself is `1`. -/
@[simp]
theorem haarSwap_mul_self (G : Type*) : haarSwap G * haarSwap G = 1 := by
  ext ⟨i, x⟩
  · exact zmod_two_add_one_add_one i
  · rfl

/-- `haarSwap G` has order dividing `2` (`haarSwap G ^ 2 = 1`). -/
@[simp]
theorem haarSwap_sq (G : Type*) : haarSwap G ^ 2 = 1 := by
  rw [sq, haarSwap_mul_self]

/-- Lift `\widehat{\sigma} : (i, x) ↦ (i, \sigma x)` of a permutation `\sigma : Equiv.Perm G` to
`ZMod 2 × G`. -/
def haarLiftPerm {G : Type*} (σ : Equiv.Perm G) : Equiv.Perm (ZMod 2 × G) :=
  Equiv.prodCongr (Equiv.refl (ZMod 2)) σ

/-- Definitional unfolding of `haarLiftPerm`. -/
lemma haarLiftPerm_def {G : Type*} (σ : Equiv.Perm G) :
    haarLiftPerm σ = Equiv.prodCongr (Equiv.refl (ZMod 2)) σ := rfl

/-- Evaluation of `haarLiftPerm σ` on `(i, x)`. -/
@[simp, grind =]
theorem haarLiftPerm_apply {G : Type*} (σ : Equiv.Perm G) (i : ZMod 2) (x : G) :
    haarLiftPerm σ (i, x) = (i, σ x) := rfl

/-- Group homomorphism `Equiv.Perm G →* Equiv.Perm (ZMod 2 × G)` lifting permutations fiberwise. -/
def haarLiftPermHom (G : Type*) : Equiv.Perm G →* Equiv.Perm (ZMod 2 × G) where
  toFun := haarLiftPerm
  map_one' := by ext ⟨i, x⟩ <;> rfl
  map_mul' _ _ := by ext ⟨i, x⟩ <;> rfl

/-- Evaluation of `haarLiftPermHom G σ`. -/
@[simp, grind =]
theorem haarLiftPermHom_apply {G : Type*} (σ : Equiv.Perm G) :
    haarLiftPermHom G σ = haarLiftPerm σ := rfl

/-- Injectivity of `haarLiftPermHom G`. -/
theorem haarLiftPermHom_injective (G : Type*) :
    Function.Injective (haarLiftPermHom G) := by
  intro σ τ h
  ext x
  have hx := Equiv.congr_fun h (0, x)
  exact congrArg Prod.snd hx

/-- Group homomorphism `MulAut G →* Equiv.Perm (ZMod 2 × G)` sending `\alpha` to
`\widehat{\alpha}`. -/
def haarLiftAutHom (G : Type*) [Group G] : MulAut G →* Equiv.Perm (ZMod 2 × G) :=
  (haarLiftPermHom G).comp (MulAut.toPerm G)

/-- Definitional unfolding of `haarLiftAutHom`. -/
lemma haarLiftAutHom_def (G : Type*) [Group G] (α : MulAut G) :
    haarLiftAutHom G α = haarLiftPerm (MulAut.toPerm G α) := rfl

/-- Evaluation of `haarLiftAutHom G α` on `(i, x)`. -/
@[simp, grind =]
theorem haarLiftAutHom_apply {G : Type*} [Group G] (α : MulAut G) (i : ZMod 2) (x : G) :
    haarLiftAutHom G α (i, x) = (i, α x) := rfl

/-- Injectivity of `haarLiftAutHom G`. -/
theorem haarLiftAutHom_injective (G : Type*) [Group G] :
    Function.Injective (haarLiftAutHom G) := by
  intro α β h
  ext x
  have hx := Equiv.congr_fun h (0, x)
  exact congrArg Prod.snd hx

/-- Subgroup `\bar{G} ≤ Equiv.Perm (ZMod 2 × G)` of upper right translations. -/
def haarRightUpperSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
  (haarRightUpperHom G).range

/-- Definitional unfolding of `haarRightUpperSubgroup`. -/
lemma haarRightUpperSubgroup_def (G : Type*) [Group G] :
    haarRightUpperSubgroup G = (haarRightUpperHom G).range := rfl

/-- Subgroup `\widetilde{G} ≤ Equiv.Perm (ZMod 2 × G)` of lower right translations. -/
def haarRightLowerSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
  (haarRightLowerHom G).range

/-- Definitional unfolding of `haarRightLowerSubgroup`. -/
lemma haarRightLowerSubgroup_def (G : Type*) [Group G] :
    haarRightLowerSubgroup G = (haarRightLowerHom G).range := rfl

/-- Subgroup `\widehat{\mathrm{Aut}(G)} ≤ Equiv.Perm (ZMod 2 × G)` of lifted group
automorhisms. -/
def haarLiftAutSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
  (haarLiftAutHom G).range

/-- Definitional unfolding of `haarLiftAutSubgroup`. -/
lemma haarLiftAutSubgroup_def (G : Type*) [Group G] :
    haarLiftAutSubgroup G = (haarLiftAutHom G).range := rfl

/-- Cyclic subgroup `\langle \tau \rangle ≤ Equiv.Perm (ZMod 2 × G)` generated by `haarSwap G`. -/
def haarSwapSubgroup (G : Type*) : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
  Subgroup.zpowers (haarSwap G)

/-- Definitional unfolding of `haarSwapSubgroup`. -/
lemma haarSwapSubgroup_def (G : Type*) :
    haarSwapSubgroup G = Subgroup.zpowers (haarSwap G) := rfl

/-- Conjugating `haarRightUpper g` by `haarSwap G` yields `haarRightLower g`. -/
theorem haarRightLower_eq_conj_haarSwap {G : Type*} [Group G] (g : G) :
    (haarSwap G)⁻¹ * haarRightUpper g * haarSwap G = haarRightLower g := by
  ext ⟨i, x⟩
  · fin_cases i
    · change (0 : ZMod 2) + 1 + 1 = 0
      exact zmod_two_add_one_add_one 0
    · change (1 : ZMod 2) + 1 + 1 = 1
      exact zmod_two_add_one_add_one 1
  · fin_cases i
    · change ((haarSwap G) (haarRightUpper g (1, x))).2 = (haarRightLower g (0, x)).2
      simp
    · change ((haarSwap G) (haarRightUpper g (0, x))).2 = (haarRightLower g (1, x)).2
      simp

/-- Conjugating `haarRightLower g` by `haarSwap G` yields `haarRightUpper g`. -/
theorem haarRightUpper_eq_conj_haarSwap {G : Type*} [Group G] (g : G) :
    (haarSwap G)⁻¹ * haarRightLower g * haarSwap G = haarRightUpper g := by
  ext ⟨i, x⟩
  · fin_cases i
    · change (0 : ZMod 2) + 1 + 1 = 0
      exact zmod_two_add_one_add_one 0
    · change (1 : ZMod 2) + 1 + 1 = 1
      exact zmod_two_add_one_add_one 1
  · fin_cases i
    · change ((haarSwap G) (haarRightLower g (1, x))).2 = (haarRightUpper g (0, x)).2
      simp
    · change ((haarSwap G) (haarRightLower g (0, x))).2 = (haarRightUpper g (1, x)).2
      simp

/-- Every lower right translation commutes with every upper right translation. -/
theorem haarRightLower_commute_haarRightUpper {G : Type*} [Group G] (g h : G) :
    Commute (haarRightLower g) (haarRightUpper h) := by
  rw [commute_iff_eq]
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hi]
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hi]

/-- Group homomorphism `G × G →* Equiv.Perm (ZMod 2 × G)` sending `(h, g)` to
`haarRightLower h * haarRightUpper g`. -/
def haarRightProdHom (G : Type*) [Group G] : G × G →* Equiv.Perm (ZMod 2 × G) where
  toFun p := haarRightLower p.1 * haarRightUpper p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, haarRightLower_mul, haarRightUpper_mul]
    calc
      haarRightLower p.1 * haarRightLower q.1 * (haarRightUpper p.2 * haarRightUpper q.2)
          = haarRightLower p.1 * (haarRightLower q.1 * haarRightUpper p.2) *
              haarRightUpper q.2 := by group
      _ = haarRightLower p.1 * (haarRightUpper p.2 * haarRightLower q.1) *
              haarRightUpper q.2 := by rw [(haarRightLower_commute_haarRightUpper q.1 p.2).eq]
      _ = haarRightLower p.1 * haarRightUpper p.2 *
              (haarRightLower q.1 * haarRightUpper q.2) := by group

/-- Injectivity of `haarRightProdHom G`. -/
theorem haarRightProdHom_injective (G : Type*) [Group G] :
    Function.Injective (haarRightProdHom G) := by
  rintro ⟨h₁, g₁⟩ ⟨h₂, g₂⟩ heq
  have h0 := congrArg Prod.snd (Equiv.congr_fun heq (0, 1))
  have h1 := congrArg Prod.snd (Equiv.congr_fun heq (1, 1))
  simp only [haarRightProdHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.Perm.mul_apply,
    haarRightUpper_apply_zero, haarRightLower_apply_zero, one_mul,
    haarRightUpper_apply_one, haarRightLower_apply_one] at h0 h1
  exact Prod.ext (inv_inj.mp h0) (inv_inj.mp h1)

/-- The range of `haarRightProdHom G` equals `haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G`.
-/
theorem range_haarRightProdHom (G : Type*) [Group G] :
    (haarRightProdHom G).range = haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G := by
  apply le_antisymm
  · rintro _ ⟨⟨h, g⟩, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ⟨h, rfl⟩) (Subgroup.mem_sup_right ⟨g, rfl⟩)
  · rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨h, rfl⟩
      exact ⟨(h, 1), by simp [haarRightProdHom]⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨(1, g), by simp [haarRightProdHom]⟩

/-- Explicit multiplicative isomorphism `(haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) ≃*
G × G`. -/
noncomputable def haarRightSubgroupMulEquivProd (G : Type*) [Group G] :
    ↥(haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) ≃* G × G :=
  (MulEquiv.subgroupCongr (range_haarRightProdHom G).symm).trans
    (MonoidHom.ofInjective (haarRightProdHom_injective G)).symm

private lemma haarSwap_commute_haarLeftTrans {G : Type*} [Group G] (g : G) :
    haarSwap G * haarLeftTrans g = haarLeftTrans g * haarSwap G := by
  ext ⟨i, x⟩ <;> rfl

private lemma haarRightLower_commute_haarLeftTrans {G : Type*} [Group G] (h g : G) :
    haarRightLower h * haarLeftTrans g = haarLeftTrans g * haarRightLower h := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi]
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi, mul_assoc]

private lemma haarRightUpper_commute_haarLeftTrans {G : Type*} [Group G] (h g : G) :
    haarRightUpper h * haarLeftTrans g = haarLeftTrans g * haarRightUpper h := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi]
  · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi, mul_assoc]

private lemma haarLiftAut_conj_haarLeftTrans {G : Type*} [Group G] (α : MulAut G) (g : G) :
    haarLiftAutHom G α * haarLeftTrans g * (haarLiftAutHom G α)⁻¹ =
      haarLeftTrans (α g) := by
  ext ⟨i, x⟩
  · rfl
  · change α (g * α.symm x) = α g * x
    rw [map_mul, MulEquiv.apply_symm_apply]

lemma haarSwap_mem_normalizer {G : Type*} [Group G] :
    haarSwap G ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro φ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change haarLeftTrans g = haarSwap G * haarLeftTrans g * (haarSwap G)⁻¹
    rw [haarSwap_commute_haarLeftTrans, mul_assoc, haarSwap_inv, haarSwap_mul_self, mul_one]
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change haarLeftTrans g = φ
    have hlt : haarLeftTrans g = haarSwap G * φ * (haarSwap G)⁻¹ := by
      change haarLeftRegHom G g = _ at hg
      rw [← hg]
      rfl
    calc
      haarLeftTrans g = haarSwap G * haarLeftTrans g * (haarSwap G)⁻¹ := by
        rw [haarSwap_commute_haarLeftTrans, mul_assoc, haarSwap_inv, haarSwap_mul_self, mul_one]
      _ = haarSwap G * (haarSwap G * φ * (haarSwap G)⁻¹) * (haarSwap G)⁻¹ := by rw [hlt]
      _ = φ := by
        rw [haarSwap_inv]
        calc
          haarSwap G * (haarSwap G * φ * haarSwap G) * haarSwap G
              = (haarSwap G * haarSwap G) * φ * (haarSwap G * haarSwap G) := by group
          _ = φ := by rw [haarSwap_mul_self, one_mul, mul_one]

lemma haarLiftAut_mem_normalizer {G : Type*} [Group G] (α : MulAut G) :
    haarLiftAutHom G α ∈
      Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro φ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨α g, (haarLiftAut_conj_haarLeftTrans α g).symm⟩
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨α⁻¹ g, ?_⟩
    have hlt : haarLeftTrans g = haarLiftAutHom G α * φ * (haarLiftAutHom G α)⁻¹ := by
      change haarLeftRegHom G g = _ at hg
      rw [← hg]
      rfl
    have hinv := haarLiftAut_conj_haarLeftTrans α⁻¹ g
    rw [map_inv, inv_inv] at hinv
    change haarLeftTrans (α⁻¹ g) = φ
    calc
      haarLeftTrans (α⁻¹ g)
          = (haarLiftAutHom G α)⁻¹ * haarLeftTrans g * haarLiftAutHom G α := hinv.symm
      _ = (haarLiftAutHom G α)⁻¹ * (haarLiftAutHom G α * φ * (haarLiftAutHom G α)⁻¹) *
            haarLiftAutHom G α := by rw [hlt]
      _ = φ := by group

lemma haarRightLower_mem_normalizer {G : Type*} [Group G] (h : G) :
    haarRightLower h ∈
      Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro φ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change haarLeftTrans g = haarRightLower h * haarLeftTrans g * (haarRightLower h)⁻¹
    rw [haarRightLower_commute_haarLeftTrans, mul_inv_cancel_right]
  · intro hφ
    rcases hφ with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hlt : haarLeftTrans g = haarRightLower h * φ * (haarRightLower h)⁻¹ := by
      change haarLeftRegHom G g = _ at hg
      rw [← hg]
      rfl
    change haarLeftTrans g = φ
    calc
      haarLeftTrans g
          = (haarRightLower h)⁻¹ * (haarRightLower h * haarLeftTrans g) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (haarRightLower h)⁻¹ * (haarLeftTrans g * haarRightLower h) := by
        rw [haarRightLower_commute_haarLeftTrans]
      _ = (haarRightLower h)⁻¹ * (haarRightLower h * φ * (haarRightLower h)⁻¹) *
            haarRightLower h := by rw [← hlt, mul_assoc]
      _ = φ := by group

lemma haarRightUpper_mem_normalizer {G : Type*} [Group G] (g : G) :
    haarRightUpper g ∈
      Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro φ
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change haarLeftTrans k = haarRightUpper g * haarLeftTrans k * (haarRightUpper g)⁻¹
    rw [haarRightUpper_commute_haarLeftTrans, mul_inv_cancel_right]
  · intro hφ
    rcases hφ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hlt : haarLeftTrans k = haarRightUpper g * φ * (haarRightUpper g)⁻¹ := by
      change haarLeftRegHom G k = _ at hk
      rw [← hk]
      rfl
    change haarLeftTrans k = φ
    calc
      haarLeftTrans k
          = (haarRightUpper g)⁻¹ * (haarRightUpper g * haarLeftTrans k) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (haarRightUpper g)⁻¹ * (haarLeftTrans k * haarRightUpper g) := by
        rw [haarRightUpper_commute_haarLeftTrans]
      _ = (haarRightUpper g)⁻¹ * (haarRightUpper g * φ * (haarRightUpper g)⁻¹) *
            haarRightUpper g := by rw [← hlt, mul_assoc]
      _ = φ := by group

/-- Algebraic conjugation rule `\widehat{\alpha} \widetilde{h} = \widetilde{\alpha(h)}
\widehat{\alpha}`. -/
theorem haarLiftAut_mul_haarRightLower {G : Type*} [Group G] (α : MulAut G) (h : G) :
    haarLiftAutHom G α * haarRightLower h =
      haarRightLower (α h) * haarLiftAutHom G α := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, hi]
  · by_cases hi : i = 0
    · subst hi
      change α (x * h⁻¹) = α x * (α h)⁻¹
      rw [map_mul, map_inv]
    · simp [haarRightLower_def, hi]

/-- Algebraic conjugation rule `\widehat{\alpha} \bar{g} = \overline{\alpha(g)} \widehat{\alpha}`.
-/
theorem haarLiftAut_mul_haarRightUpper {G : Type*} [Group G] (α : MulAut G) (g : G) :
    haarLiftAutHom G α * haarRightUpper g =
      haarRightUpper (α g) * haarLiftAutHom G α := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightUpper_def, hi]
  · by_cases hi : i = 0
    · subst hi
      simp [haarRightUpper_def]
    · change (haarLiftAutHom G α (haarRightUpper g (i, x))).2 =
        (haarRightUpper (α g) (haarLiftAutHom G α (i, x))).2
      have h1 : haarRightUpper g (i, x) = (i, x * g⁻¹) := by simp [haarRightUpper_def, hi]
      rw [h1, haarLiftAutHom_apply, haarLiftAutHom_apply]
      have h2 : haarRightUpper (α g) (i, α x) = (i, α x * (α g)⁻¹) := by
        simp [haarRightUpper_def, hi]
      rw [h2, map_mul, map_inv]

/-- Any permutation of `G` centralizing `leftRegSubgroup G` is a right multiplication
`Equiv.mulRight g⁻¹` for a unique `g : G` (`g = (σ 1)⁻¹`). -/
theorem mem_centralizer_leftRegSubgroup_iff {G : Type*} [Group G] (σ : Equiv.Perm G) :
    σ ∈ Subgroup.centralizer (leftRegSubgroup G : Set (Equiv.Perm G)) ↔
      ∃ g : G, σ = Equiv.mulRight g⁻¹ := by
  constructor
  · intro hσ
    refine ⟨(σ 1)⁻¹, ?_⟩
    have hmul : Equiv.mulRight (σ 1)⁻¹ ∈
        Subgroup.centralizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨k, rfl⟩
      ext x
      simp [mul_assoc]
    have hfix : (σ * Equiv.mulRight (σ 1)⁻¹) 1 = 1 := by
      change σ (1 * (σ 1)⁻¹) = 1
      rw [one_mul]
      have hcomm := (Subgroup.mem_centralizer_iff.mp hσ) (leftTrans (σ 1)) ⟨σ 1, rfl⟩
      have h2 := Equiv.congr_fun hcomm (σ 1)⁻¹
      have h2' : σ 1 * σ (σ 1)⁻¹ = σ (σ 1 * (σ 1)⁻¹) := h2
      rw [mul_inv_cancel] at h2'
      have h3 : σ (σ 1)⁻¹ = 1 := by
        calc
          σ (σ 1)⁻¹ = ((σ 1)⁻¹ * σ 1) * σ (σ 1)⁻¹ := by rw [inv_mul_cancel, one_mul]
          _ = (σ 1)⁻¹ * (σ 1 * σ (σ 1)⁻¹) := by rw [mul_assoc]
          _ = (σ 1)⁻¹ * σ 1 := by rw [h2']
          _ = 1 := inv_mul_cancel (σ 1)
      exact h3
    have hquot : σ * Equiv.mulRight (σ 1)⁻¹ ∈
        Subgroup.centralizer (leftRegSubgroup G : Set (Equiv.Perm G)) :=
      mul_mem hσ hmul
    have hone := Subgroup.eq_one_of_mem_centralizer_of_apply_eq
      (isPretransitive_leftRegSubgroup G) hquot hfix
    have hinv : Equiv.mulRight (σ 1)⁻¹ = (Equiv.mulRight (σ 1))⁻¹ := by
      ext x; simp
    rw [hinv] at hone
    have heq := eq_of_mul_inv_eq_one hone
    rw [heq]
    ext x
    simp
  · rintro ⟨g, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    ext x
    simp [mul_assoc]

private lemma normalizer_preserves_or_swaps_parts {G : Type*} [Group G]
    {φ : Equiv.Perm (ZMod 2 × G)}
    (hφ : φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G)))) :
    ∃ i : ZMod 2, ∀ p : ZMod 2 × G, (φ p).1 = p.1 + i := by
  let i := (φ (0, 1)).1
  refine ⟨i, ?_⟩
  rintro ⟨j, x⟩
  fin_cases j
  · have hmem : haarLeftTrans x ∈ haarLeftRegSubgroup G := ⟨x, rfl⟩
    have hconj : φ * haarLeftTrans x * φ⁻¹ ∈ haarLeftRegSubgroup G :=
      (Subgroup.mem_normalizer_iff.mp hφ (haarLeftTrans x)).mp hmem
    rcases hconj with ⟨k, hk⟩
    have happ := Equiv.congr_fun hk (φ (0, 1))
    have hinv0 : φ⁻¹ (φ (0, 1)) = (0, 1) := φ.symm_apply_apply (0, 1)
    have hmul : (φ * haarLeftTrans x * φ⁻¹) (φ (0, 1)) = φ (0, x) := by
      change φ (haarLeftTrans x (φ⁻¹ (φ (0, 1)))) = φ (0, x)
      rw [hinv0, haarLeftTrans_apply, mul_one]
    rw [hmul] at happ
    have hfst : (haarLeftTrans k (φ (0, 1))).1 = (φ (0, x)).1 := by
      change ((haarLeftRegHom G k) (φ (0, 1))).1 = (φ (0, x)).1
      rw [happ]
    have h01 : (haarLeftTrans k (φ (0, 1))).1 = (φ (0, 1)).1 := rfl
    change (φ (0, x)).1 = 0 + i
    rw [zero_add]
    exact hfst.symm.trans h01
  · obtain ⟨y, hy⟩ : ∃ y : G, φ (1, 1) = (1 + i, y) := by
      refine ⟨(φ (1, 1)).2, Prod.ext ?_ rfl⟩
      by_contra hne
      have heq0 : (φ (1, 1)).1 = i := by
        have hlt1 : (φ (1, 1)).1.val < 2 := (φ (1, 1)).1.isLt
        have hlt2 : i.val < 2 := i.isLt
        have hne_val : (φ (1, 1)).1.val ≠ (1 + i).val := fun hv ↦ hne (Fin.ext hv)
        have hsum_val : (1 + i).val = (1 + i.val) % 2 := ZMod.val_add 1 i
        have hval_eq : (φ (1, 1)).1.val = i.val := by omega
        exact Fin.ext hval_eq
      have h01 : φ (0, 1) = (i, (φ (0, 1)).2) := Prod.ext rfl rfl
      have h11 : φ (1, 1) = (i, (φ (1, 1)).2) := Prod.ext heq0 rfl
      let t := (φ (1, 1)).2 * ((φ (0, 1)).2)⁻¹
      have ht_mem : haarLeftTrans t ∈ haarLeftRegSubgroup G := ⟨t, rfl⟩
      have hback : φ⁻¹ * haarLeftTrans t * φ ∈ haarLeftRegSubgroup G := by
        have hinv : φ⁻¹ ∈
            Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :=
          inv_mem hφ
        exact (Subgroup.mem_normalizer_iff.mp hinv (haarLeftTrans t)).mp ht_mem
      rcases hback with ⟨k, hk⟩
      have happ := Equiv.congr_fun hk (0, 1)
      have htarget : haarLeftTrans t (φ (0, 1)) = φ (1, 1) := by
        rw [h01, h11, haarLeftTrans_apply]
        simp [t]
      have hlhs : (φ⁻¹ * haarLeftTrans t * φ) (0, 1) = (1, 1) := by
        change φ⁻¹ (haarLeftTrans t (φ (0, 1))) = (1, 1)
        rw [htarget]
        exact φ.symm_apply_apply (1, 1)
      have hfst : (haarLeftTrans k (0, 1)).1 = (1 : ZMod 2) := congrArg Prod.fst (happ.trans hlhs)
      rw [haarLeftTrans_apply] at hfst
      exact zero_ne_one hfst
    have hmem : haarLeftTrans x ∈ haarLeftRegSubgroup G := ⟨x, rfl⟩
    have hconj : φ * haarLeftTrans x * φ⁻¹ ∈ haarLeftRegSubgroup G :=
      (Subgroup.mem_normalizer_iff.mp hφ (haarLeftTrans x)).mp hmem
    rcases hconj with ⟨k, hk⟩
    have happ := Equiv.congr_fun hk (φ (1, 1))
    have hinv1 : φ⁻¹ (φ (1, 1)) = (1, 1) := φ.symm_apply_apply (1, 1)
    have hmul : (φ * haarLeftTrans x * φ⁻¹) (φ (1, 1)) = φ (1, x) := by
      change φ (haarLeftTrans x (φ⁻¹ (φ (1, 1)))) = φ (1, x)
      rw [hinv1, haarLeftTrans_apply, mul_one]
    rw [hmul] at happ
    have hfst : (haarLeftTrans k (φ (1, 1))).1 = (φ (1, x)).1 := by
      change ((haarLeftRegHom G k) (φ (1, 1))).1 = (φ (1, x)).1
      rw [happ]
    rw [hy, haarLeftTrans_apply] at hfst
    exact hfst.symm

private def normalizerAutOfFix {G : Type*} [Group G]
    (δ : Equiv.Perm (ZMod 2 × G))
    (hδ : δ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))))
    (hfst : ∀ p : ZMod 2 × G, (δ p).1 = p.1) (hfix : δ (0, 1) = (0, 1)) : MulAut G where
  toFun x := (δ (0, x)).2
  invFun y := (δ.symm (0, y)).2
  left_inv x := by
    have h0 : (0, (δ (0, x)).2) = δ (0, x) := Prod.ext (hfst (0, x)).symm rfl
    change (δ.symm (0, (δ (0, x)).2)).2 = x
    rw [h0, δ.symm_apply_apply]
  right_inv y := by
    have hinv : (0, (δ.symm (0, y)).2) = δ.symm (0, y) := by
      have h1 : (δ (δ.symm (0, y))).1 = (δ.symm (0, y)).1 := hfst (δ.symm (0, y))
      rw [δ.apply_symm_apply] at h1
      exact Prod.ext h1 rfl
    change (δ (0, (δ.symm (0, y)).2)).2 = y
    rw [hinv, δ.apply_symm_apply]
  map_mul' x y := by
    have hmem : haarLeftTrans x ∈ haarLeftRegSubgroup G := ⟨x, rfl⟩
    have hconj : δ * haarLeftTrans x * δ⁻¹ ∈ haarLeftRegSubgroup G :=
      (Subgroup.mem_normalizer_iff.mp hδ (haarLeftTrans x)).mp hmem
    rcases hconj with ⟨k, hk⟩
    have h1 := Equiv.congr_fun hk (0, 1)
    have hinv01 : δ⁻¹ (0, 1) = (0, 1) := (Equiv.symm_apply_eq δ).mpr hfix.symm
    have hlhs1 : (δ * haarLeftTrans x * δ⁻¹) (0, 1) = δ (0, x) := by
      change δ (haarLeftTrans x (δ⁻¹ (0, 1))) = δ (0, x)
      rw [hinv01, haarLeftTrans_apply, mul_one]
    have hk_eq : k = (δ (0, x)).2 := by
      have hsnd := congrArg Prod.snd (h1.trans hlhs1)
      simpa using hsnd
    have hy := Equiv.congr_fun hk (δ (0, y))
    have hinv_y : δ⁻¹ (δ (0, y)) = (0, y) := δ.symm_apply_apply (0, y)
    have hlhsy : (δ * haarLeftTrans x * δ⁻¹) (δ (0, y)) = δ (0, x * y) := by
      change δ (haarLeftTrans x (δ⁻¹ (δ (0, y)))) = δ (0, x * y)
      rw [hinv_y, haarLeftTrans_apply]
    have hy_snd := congrArg Prod.snd (hy.trans hlhsy)
    change k * (δ (0, y)).2 = (δ (0, x * y)).2 at hy_snd
    rw [← hy_snd, hk_eq]

/-- Explicit elementwise characterization of the normalizer `N_{Sym(ZMod 2 × G)}(\widehat{G}_L)`.
-/
theorem normalizer_haarLeftRegSubgroup (G : Type*) [Group G] (φ : Equiv.Perm (ZMod 2 × G)) :
    φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) ↔
      ∃ (i : ZMod 2) (α : MulAut G) (h g : G),
        φ = (if i = 0 then 1 else haarSwap G) * haarLiftAutHom G α *
          haarRightLower h * haarRightUpper g := by
  constructor
  · intro hφ
    obtain ⟨i, hi⟩ := normalizer_preserves_or_swaps_parts hφ
    let τi : Equiv.Perm (ZMod 2 × G) := if i = 0 then 1 else haarSwap G
    have hτi_norm : τi ∈
        Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) := by
      dsimp [τi]
      split_ifs
      · exact one_mem _
      · exact haarSwap_mem_normalizer
    let ω : Equiv.Perm (ZMod 2 × G) := τi⁻¹ * φ
    have hω_norm : ω ∈
        Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :=
      mul_mem (inv_mem hτi_norm) hφ
    have hω_fst : ∀ p : ZMod 2 × G, (ω p).1 = p.1 := by
      rintro ⟨j, x⟩
      have hφp := hi (j, x)
      by_cases hi0 : i = 0
      · have hτ : τi = 1 := ite_eq_left hi0
        change (τi⁻¹ (φ (j, x))).1 = j
        rw [hτ, inv_one, Equiv.Perm.one_apply, hφp, hi0, add_zero]
      · have hi1 : i = 1 := by
          fin_cases i
          · exact False.elim (hi0 rfl)
          · rfl
        have hτ : τi = haarSwap G := ite_eq_right hi0
        change (τi⁻¹ (φ (j, x))).1 = j
        rw [hτ, haarSwap_inv, haarSwap_apply, hφp, hi1]
        exact zmod_two_add_one_add_one j
    let x0 : G := (ω (0, 1)).2
    let δ : Equiv.Perm (ZMod 2 × G) := haarRightLower x0 * ω
    have hδ_norm : δ ∈
        Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :=
      mul_mem (haarRightLower_mem_normalizer x0) hω_norm
    have hδ_fst : ∀ p : ZMod 2 × G, (δ p).1 = p.1 := by
      rintro ⟨j, x⟩
      have hωp : ω (j, x) = (j, (ω (j, x)).2) := Prod.ext (hω_fst (j, x)) rfl
      change (haarRightLower x0 (ω (j, x))).1 = j
      rw [hωp]
      by_cases hj : j = 0 <;> simp [haarRightLower_def, hj]
    have hδ_fix0 : δ (0, 1) = (0, 1) := by
      have hω01 : ω (0, 1) = (0, x0) := Prod.ext (hω_fst (0, 1)) rfl
      change haarRightLower x0 (ω (0, 1)) = (0, 1)
      rw [hω01, haarRightLower_apply_zero, mul_inv_cancel]
    let α : MulAut G := normalizerAutOfFix δ hδ_norm hδ_fst hδ_fix0
    let η : Equiv.Perm (ZMod 2 × G) := (haarLiftAutHom G α)⁻¹ * δ
    have hη_norm : η ∈
        Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :=
      mul_mem (inv_mem (haarLiftAut_mem_normalizer α)) hδ_norm
    have hη_fst : ∀ p : ZMod 2 × G, (η p).1 = p.1 := by
      intro p
      change ((haarLiftAutHom G α⁻¹) (δ p)).1 = p.1
      have hδp : δ p = (p.1, (δ p).2) := Prod.ext (hδ_fst p) rfl
      rw [hδp, haarLiftAutHom_apply]
    have hη_zero : ∀ x : G, η (0, x) = (0, x) := by
      intro x
      have hδx : δ (0, x) = (0, α x) := Prod.ext (hδ_fst (0, x)) rfl
      change haarLiftAutHom G α⁻¹ (δ (0, x)) = (0, x)
      rw [hδx, haarLiftAutHom_apply, MulAut.inv_apply_self]
    have hη_comm : ∀ g : G, η * haarLeftTrans g = haarLeftTrans g * η := by
      intro g
      have hmem : haarLeftTrans g ∈ haarLeftRegSubgroup G := ⟨g, rfl⟩
      have hconj : η * haarLeftTrans g * η⁻¹ ∈ haarLeftRegSubgroup G :=
        (Subgroup.mem_normalizer_iff.mp hη_norm (haarLeftTrans g)).mp hmem
      rcases hconj with ⟨k, hk⟩
      have h0 := Equiv.congr_fun hk (0, 1)
      have hηinv01 : η⁻¹ (0, 1) = (0, 1) :=
        (Equiv.symm_apply_eq η).mpr (hη_zero 1).symm
      have hlhs : (η * haarLeftTrans g * η⁻¹) (0, 1) = (0, g) := by
        change η (haarLeftTrans g (η⁻¹ (0, 1))) = (0, g)
        rw [hηinv01, haarLeftTrans_apply, mul_one, hη_zero]
      have hk_eq : k = g := by
        have hsnd := congrArg Prod.snd (h0.trans hlhs)
        simpa using hsnd
      subst hk_eq
      have hlt : η * haarLeftTrans k * η⁻¹ = haarLeftTrans k := hk.symm
      calc
        η * haarLeftTrans k = (η * haarLeftTrans k * η⁻¹) * η := by group
        _ = haarLeftTrans k * η := by rw [hlt]
    let g1 : G := ((η (1, 1)).2)⁻¹
    have hη_eq : η = haarRightUpper g1 := by
      ext ⟨j, x⟩
      · by_cases hj : j = 0
        · subst hj
          rw [hη_zero x, haarRightUpper_apply_zero]
        · have hj1 : j = 1 := by
            fin_cases j
            · exact False.elim (hj rfl)
            · rfl
          subst hj1
          have hcomm_x := Equiv.congr_fun (hη_comm x) (1, 1)
          have hη11 : η (1, 1) = (1, g1⁻¹) := Prod.ext (hη_fst (1, 1)) (by simp [g1])
          have hrhs : (haarLeftTrans x * η) (1, 1) = (1, x * g1⁻¹) := by
            change haarLeftTrans x (η (1, 1)) = (1, x * g1⁻¹)
            rw [hη11, haarLeftTrans_apply]
          have hlhs : (η * haarLeftTrans x) (1, 1) = η (1, x) := by
            change η (haarLeftTrans x (1, 1)) = η (1, x)
            rw [haarLeftTrans_apply, mul_one]
          have heq := hlhs.symm.trans (hcomm_x.trans hrhs)
          rw [heq, haarRightUpper_apply_one]
      · by_cases hj : j = 0
        · subst hj
          rw [hη_zero x, haarRightUpper_apply_zero]
        · have hj1 : j = 1 := by
            fin_cases j
            · exact False.elim (hj rfl)
            · rfl
          subst hj1
          have hcomm_x := Equiv.congr_fun (hη_comm x) (1, 1)
          have hη11 : η (1, 1) = (1, g1⁻¹) := Prod.ext (hη_fst (1, 1)) (by simp [g1])
          have hrhs : (haarLeftTrans x * η) (1, 1) = (1, x * g1⁻¹) := by
            change haarLeftTrans x (η (1, 1)) = (1, x * g1⁻¹)
            rw [hη11, haarLeftTrans_apply]
          have hlhs : (η * haarLeftTrans x) (1, 1) = η (1, x) := by
            change η (haarLeftTrans x (1, 1)) = η (1, x)
            rw [haarLeftTrans_apply, mul_one]
          have heq := hlhs.symm.trans (hcomm_x.trans hrhs)
          rw [heq, haarRightUpper_apply_one]
    have hδ_eq : δ = haarLiftAutHom G α * haarRightUpper g1 := by
      calc
        δ = haarLiftAutHom G α * η := by simp [η]
        _ = haarLiftAutHom G α * haarRightUpper g1 := by rw [hη_eq]
    have hω_eq : ω = haarRightLower x0⁻¹ * haarLiftAutHom G α * haarRightUpper g1 := by
      calc
        ω = (haarRightLower x0)⁻¹ * (haarRightLower x0 * ω) := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = (haarRightLower x0)⁻¹ * δ := rfl
        _ = haarRightLower x0⁻¹ * (haarLiftAutHom G α * haarRightUpper g1) := by
          rw [haarRightLower_inv, hδ_eq]
        _ = haarRightLower x0⁻¹ * haarLiftAutHom G α * haarRightUpper g1 := by group
    have hswap_order : haarRightLower x0⁻¹ * haarLiftAutHom G α =
        haarLiftAutHom G α * haarRightLower (α⁻¹ x0⁻¹) := by
      have := haarLiftAut_mul_haarRightLower α (α⁻¹ x0⁻¹)
      rw [MulAut.apply_inv_self] at this
      exact this.symm
    refine ⟨i, α, α⁻¹ x0⁻¹, g1, ?_⟩
    calc
      φ = τi * (τi⁻¹ * φ) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = τi * ω := rfl
      _ = τi * (haarRightLower x0⁻¹ * haarLiftAutHom G α * haarRightUpper g1) := by rw [hω_eq]
      _ = τi * (haarLiftAutHom G α * haarRightLower (α⁻¹ x0⁻¹) * haarRightUpper g1) := by
        rw [hswap_order]
      _ = τi * haarLiftAutHom G α * haarRightLower (α⁻¹ x0⁻¹) * haarRightUpper g1 := by group
  · rintro ⟨i, α, h, g, rfl⟩
    refine mul_mem (mul_mem (mul_mem ?_ (haarLiftAut_mem_normalizer α))
      (haarRightLower_mem_normalizer h)) (haarRightUpper_mem_normalizer g)
    split_ifs
    · exact one_mem _
    · exact haarSwap_mem_normalizer

/-- Subgroup-join equality for the normalizer of `haarLeftRegSubgroup G`:
`N(\widehat{G}_L) = \langle \tau \rangle \sqcup \widehat{\mathrm{Aut}(G)} \sqcup
(\widetilde{G} \sqcup \bar{G})`. -/
theorem normalizer_haarLeftRegSubgroup_eq_sup (G : Type*) [Group G] :
    Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) =
      haarSwapSubgroup G ⊔ haarLiftAutSubgroup G ⊔
        (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) := by
  apply le_antisymm
  · intro φ hφ
    rcases (normalizer_haarLeftRegSubgroup G φ).mp hφ with ⟨i, α, h, g, rfl⟩
    have hτ : (if i = 0 then 1 else haarSwap G) ∈
        haarSwapSubgroup G ⊔ haarLiftAutSubgroup G ⊔
          (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) := by
      refine Subgroup.mem_sup_left (Subgroup.mem_sup_left ?_)
      split_ifs
      · exact one_mem _
      · exact Subgroup.mem_zpowers (haarSwap G)
    have hα : haarLiftAutHom G α ∈
        haarSwapSubgroup G ⊔ haarLiftAutSubgroup G ⊔
          (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) :=
      Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨α, rfl⟩)
    have hh : haarRightLower h ∈
        haarSwapSubgroup G ⊔ haarLiftAutSubgroup G ⊔
          (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) :=
      Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨h, rfl⟩)
    have hg : haarRightUpper g ∈
        haarSwapSubgroup G ⊔ haarLiftAutSubgroup G ⊔
          (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) :=
      Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨g, rfl⟩)
    exact mul_mem (mul_mem (mul_mem hτ hα) hh) hg
  · rw [sup_le_iff, sup_le_iff, sup_le_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [haarSwapSubgroup_def, Subgroup.zpowers_le]
      exact haarSwap_mem_normalizer
    · rintro _ ⟨α, rfl⟩
      exact haarLiftAut_mem_normalizer α
    · rintro _ ⟨h, rfl⟩
      exact haarRightLower_mem_normalizer h
    · rintro _ ⟨g, rfl⟩
      exact haarRightUpper_mem_normalizer g

/-- Explicit factorization of `haarLeftTrans g` inside
`\widehat{\mathrm{Aut}(G)} \cdot \widetilde{G} \cdot \bar{G}` via inner conjugation. -/
theorem haarLeftTrans_eq_haarLiftAut_mul_right (G : Type*) [Group G] (g : G) :
    haarLeftTrans g =
      haarLiftAutHom G (MulAut.conj g) * haarRightLower g⁻¹ * haarRightUpper g⁻¹ := by
  ext ⟨i, x⟩
  · by_cases hi : i = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hi]
  · by_cases hi : i = 0
    · subst hi
      simp [haarRightLower_def, haarRightUpper_def, mul_assoc]
    · simp [haarRightLower_def, haarRightUpper_def, hi, mul_assoc]

/-- Inclusion `\widehat{G}_L ≤ \widehat{\mathrm{Aut}(G)} \sqcup (\widetilde{G} \sqcup \bar{G})`
inside the normalizer. -/
theorem haarLeftRegSubgroup_le_liftAut_sup_right (G : Type*) [Group G] :
    haarLeftRegSubgroup G ≤
      haarLiftAutSubgroup G ⊔ (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G) := by
  rintro _ ⟨g, rfl⟩
  change haarLeftTrans g ∈
    haarLiftAutSubgroup G ⊔ (haarRightLowerSubgroup G ⊔ haarRightUpperSubgroup G)
  rw [haarLeftTrans_eq_haarLiftAut_mul_right G g, mul_assoc]
  refine mul_mem (Subgroup.mem_sup_left ⟨MulAut.conj g, rfl⟩) ?_
  exact Subgroup.mem_sup_right
    (mul_mem (Subgroup.mem_sup_left ⟨g⁻¹, rfl⟩) (Subgroup.mem_sup_right ⟨g⁻¹, rfl⟩))

/-! ### Action of Permutations and Normalizer Elements on Graphs and Digraphs -/

/-- Pushforward `φ(Γ)` of a simple graph `Γ` along a permutation `φ : Equiv.Perm V`, defined as
`Γ.comap φ.symm` so that `u` and `v` are adjacent in `permMapGraph φ Γ` iff `φ⁻¹ u` and `φ⁻¹ v`
are adjacent in `Γ`. -/
def permMapGraph {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) : SimpleGraph V :=
  Γ.comap φ.symm

/-- Definitional unfolding of `permMapGraph`. -/
lemma permMapGraph_def {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) :
    permMapGraph φ Γ = Γ.comap φ.symm := rfl

/-- Adjacency characterization for `permMapGraph φ Γ`. -/
@[simp, grind =]
theorem permMapGraph_adj {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) (u v : V) :
    (permMapGraph φ Γ).Adj u v ↔ Γ.Adj (φ⁻¹ u) (φ⁻¹ v) := Iff.rfl

/-- Adjacency of `φ u` and `φ v` in `permMapGraph φ Γ` equals adjacency of `u` and `v` in `Γ`. -/
theorem permMapGraph_adj_apply {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) (u v : V) :
    (permMapGraph φ Γ).Adj (φ u) (φ v) ↔ Γ.Adj u v := by
  change Γ.Adj (φ.symm (φ u)) (φ.symm (φ v)) ↔ Γ.Adj u v
  rw [φ.symm_apply_apply, φ.symm_apply_apply]

/-- Canonical graph isomorphism `Γ ≃g permMapGraph φ Γ` with underlying equivalence `φ`. -/
def isoPermMapGraph {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) :
    Γ ≃g permMapGraph φ Γ where
  toEquiv := φ
  map_rel_iff' := by
    intro u v
    exact permMapGraph_adj_apply φ Γ u v

/-- Action of `1 : Equiv.Perm V` on `SimpleGraph V` is the identity. -/
@[simp]
theorem permMapGraph_one {V : Type*} (Γ : SimpleGraph V) :
    permMapGraph (1 : Equiv.Perm V) Γ = Γ := by
  ext u v; rfl

/-- Action of `φ * ψ` on `SimpleGraph V` composes `permMapGraph φ` after `permMapGraph ψ`. -/
@[simp]
theorem permMapGraph_mul {V : Type*} (φ ψ : Equiv.Perm V) (Γ : SimpleGraph V) :
    permMapGraph (φ * ψ) Γ = permMapGraph φ (permMapGraph ψ Γ) := by
  ext u v; rfl

/-- Left `MulAction` of `Equiv.Perm V` on `SimpleGraph V` via `permMapGraph`. -/
scoped instance instMulActionPermSimpleGraph {V : Type*} :
    MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul := permMapGraph
  one_smul := permMapGraph_one
  mul_smul := permMapGraph_mul

/-- Scalar multiplication `φ • Γ` on `SimpleGraph V` unfolds to `permMapGraph φ Γ`. -/
@[scoped simp]
theorem perm_smul_simpleGraph {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) :
    φ • Γ = permMapGraph φ Γ := rfl

/-- A permutation `φ` fixes `Γ` under `permMapGraph` if and only if `φ` underlies a graph
automorphism `Γ ≃g Γ`. -/
theorem permMapGraph_eq_self_iff {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) :
    permMapGraph φ Γ = Γ ↔ ∃ e : Γ ≃g Γ, e.toEquiv = φ := by
  constructor
  · intro h
    refine ⟨⟨φ, ?_⟩, rfl⟩
    intro u v
    conv_lhs => rw [← h]
    exact permMapGraph_adj_apply φ Γ u v
  · rintro ⟨e, rfl⟩
    ext u v
    exact e.symm.map_rel_iff

/-- Pushforward `φ(D)` of a digraph `D` along a permutation `φ : Equiv.Perm V`. -/
def permMapDigraph {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) : Digraph V where
  Adj u v := D.Adj (φ⁻¹ u) (φ⁻¹ v)

/-- Definitional unfolding of `permMapDigraph`. -/
lemma permMapDigraph_def {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) :
    permMapDigraph φ D = ⟨fun u v ↦ D.Adj (φ⁻¹ u) (φ⁻¹ v)⟩ := rfl

/-- Adjacency characterization for `permMapDigraph φ D`. -/
@[simp, grind =]
theorem permMapDigraph_adj {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) (u v : V) :
    (permMapDigraph φ D).Adj u v ↔ D.Adj (φ⁻¹ u) (φ⁻¹ v) := Iff.rfl

/-- Adjacency of `φ u` and `φ v` in `permMapDigraph φ D` equals adjacency in `D`. -/
theorem permMapDigraph_adj_apply {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) (u v : V) :
    (permMapDigraph φ D).Adj (φ u) (φ v) ↔ D.Adj u v := by
  change D.Adj (φ.symm (φ u)) (φ.symm (φ v)) ↔ D.Adj u v
  rw [φ.symm_apply_apply, φ.symm_apply_apply]

/-- Canonical digraph isomorphism `D.Iso (permMapDigraph φ D)` with underlying equivalence `φ`. -/
def isoPermMapDigraph {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) :
    D.Iso (permMapDigraph φ D) where
  toEquiv := φ
  map_rel_iff' := by
    intro u v
    exact permMapDigraph_adj_apply φ D u v

/-- Action of `1 : Equiv.Perm V` on `Digraph V` is the identity. -/
@[simp]
theorem permMapDigraph_one {V : Type*} (D : Digraph V) :
    permMapDigraph (1 : Equiv.Perm V) D = D := by
  ext u v; rfl

/-- Action of `φ * ψ` on `Digraph V` composes `permMapDigraph φ` after `permMapDigraph ψ`. -/
@[simp]
theorem permMapDigraph_mul {V : Type*} (φ ψ : Equiv.Perm V) (D : Digraph V) :
    permMapDigraph (φ * ψ) D = permMapDigraph φ (permMapDigraph ψ D) := by
  ext u v; rfl

/-- Left `MulAction` of `Equiv.Perm V` on `Digraph V` via `permMapDigraph`. -/
scoped instance instMulActionPermDigraph {V : Type*} :
    MulAction (Equiv.Perm V) (Digraph V) where
  smul := permMapDigraph
  one_smul := permMapDigraph_one
  mul_smul := permMapDigraph_mul

/-- Scalar multiplication `φ • D` on `Digraph V` unfolds to `permMapDigraph φ D`. -/
@[scoped simp]
theorem perm_smul_digraph {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) :
    φ • D = permMapDigraph φ D := rfl

/-- A permutation `φ` fixes `D` under `permMapDigraph` if and only if `φ` underlies a digraph
automorphism `D.Iso D`. -/
theorem permMapDigraph_eq_self_iff {V : Type*} (φ : Equiv.Perm V) (D : Digraph V) :
    permMapDigraph φ D = D ↔ ∃ e : D.Iso D, e.toEquiv = φ := by
  constructor
  · intro h
    refine ⟨⟨φ, ?_⟩, rfl⟩
    intro u v
    conv_lhs => rw [← h]
    exact permMapDigraph_adj_apply φ D u v
  · rintro ⟨e, rfl⟩
    ext u v
    exact e.symm.map_rel_iff

/-- Pushing a Cayley digraph `Digraph.cayley G S` forward along `MulAut.toPerm G α` gives
`Digraph.cayley G (α '' S)`. -/
@[simp]
theorem permMapDigraph_mulAut_cayley {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    permMapDigraph (MulAut.toPerm G α) (Digraph.cayley G S) = Digraph.cayley G (α '' S) := by
  ext x y
  rw [permMapDigraph_adj, Digraph.cayley_adj, Digraph.cayley_adj]
  change (α⁻¹ x)⁻¹ * α⁻¹ y ∈ S ↔ x⁻¹ * y ∈ α '' S
  rw [← map_inv, ← map_mul]
  exact ⟨fun h ↦ ⟨α⁻¹ (x⁻¹ * y), h, by simp⟩,
    by rintro ⟨s, hs, heq⟩; simpa [← heq] using hs⟩

/-- Pushing `haarGraph G S` forward along `haarRightUpper a` translates the connection set on the
right by `a⁻¹`: `\bar{a}(\mathrm{Haar}(G, S)) = \mathrm{Haar}(G, S \cdot \{a⁻¹\})`. -/
@[simp]
theorem permMapGraph_haarRightUpper {G : Type*} [Group G] (a : G) (S : Set G) :
    permMapGraph (haarRightUpper a) (haarGraph G S) = haarGraph G (S * {a⁻¹}) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j
  · change (haarGraph G S).Adj ((haarRightUpper a)⁻¹ (0, x)) ((haarRightUpper a)⁻¹ (0, y)) ↔
      (haarGraph G (S * {a⁻¹})).Adj (0, x) (0, y)
    simp
  · change (haarGraph G S).Adj ((haarRightUpper a)⁻¹ (0, x)) ((haarRightUpper a)⁻¹ (1, y)) ↔
      (haarGraph G (S * {a⁻¹})).Adj (0, x) (1, y)
    rw [haarRightUpper_inv, haarRightUpper_apply_zero, haarRightUpper_apply_one, inv_inv,
      haarGraph_adj_zero_one, haarGraph_adj_zero_one]
    constructor
    · intro h
      refine ⟨x⁻¹ * y * a, ?_, a⁻¹, Set.mem_singleton a⁻¹, ?_⟩
      · rw [mul_assoc]
        exact h
      · change x⁻¹ * y * a * a⁻¹ = x⁻¹ * y
        rw [mul_assoc, mul_inv_cancel, mul_one]
    · rintro ⟨s, hs, t, ht, heq⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      have hs' : x⁻¹ * y * a = s := by
        have hmul : s * a⁻¹ = x⁻¹ * y := heq
        rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]
      change x⁻¹ * (y * a) ∈ S
      rw [← mul_assoc, hs']
      exact hs
  · change (haarGraph G S).Adj ((haarRightUpper a)⁻¹ (1, x)) ((haarRightUpper a)⁻¹ (0, y)) ↔
      (haarGraph G (S * {a⁻¹})).Adj (1, x) (0, y)
    rw [haarRightUpper_inv, haarRightUpper_apply_zero, haarRightUpper_apply_one, inv_inv,
      haarGraph_adj_one_zero, haarGraph_adj_one_zero]
    constructor
    · intro h
      refine ⟨y⁻¹ * x * a, ?_, a⁻¹, Set.mem_singleton a⁻¹, ?_⟩
      · rw [mul_assoc]
        exact h
      · change y⁻¹ * x * a * a⁻¹ = y⁻¹ * x
        rw [mul_assoc, mul_inv_cancel, mul_one]
    · rintro ⟨s, hs, t, ht, heq⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      have hs' : y⁻¹ * x * a = s := by
        have hmul : s * a⁻¹ = y⁻¹ * x := heq
        rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]
      change y⁻¹ * (x * a) ∈ S
      rw [← mul_assoc, hs']
      exact hs
  · change (haarGraph G S).Adj ((haarRightUpper a)⁻¹ (1, x)) ((haarRightUpper a)⁻¹ (1, y)) ↔
      (haarGraph G (S * {a⁻¹})).Adj (1, x) (1, y)
    simp

/-- Pushing `haarGraph G S` forward along `(haarRightUpper a)⁻¹` translates the connection set on
the right by `a`: `\bar{a}^{-1}(\mathrm{Haar}(G, S)) = \mathrm{Haar}(G, S \cdot \{a\})`. -/
theorem permMapGraph_haarRightUpper_inv {G : Type*} [Group G] (a : G) (S : Set G) :
    permMapGraph (haarRightUpper a)⁻¹ (haarGraph G S) = haarGraph G (S * {a}) := by
  rw [haarRightUpper_inv, permMapGraph_haarRightUpper, inv_inv]

/-- Pushing `haarGraph G S` forward along `haarLiftAutHom G α` applies `α` to the connection set:
`\widehat{\alpha}(\mathrm{Haar}(G, S)) = \mathrm{Haar}(G, \alpha(S))`. -/
@[simp]
theorem permMapGraph_haarLiftAut {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    permMapGraph (haarLiftAutHom G α) (haarGraph G S) = haarGraph G (α '' S) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have hinv : (haarLiftAutHom G α)⁻¹ = haarLiftAutHom G α⁻¹ := (map_inv _ α).symm
  rw [permMapGraph_adj, hinv]
  fin_cases i <;> fin_cases j
  · change (haarGraph G S).Adj (haarLiftAutHom G α⁻¹ (0, x)) (haarLiftAutHom G α⁻¹ (0, y)) ↔
      (haarGraph G (α '' S)).Adj (0, x) (0, y)
    rw [haarLiftAutHom_apply, haarLiftAutHom_apply]
    simp
  · change (haarGraph G S).Adj (haarLiftAutHom G α⁻¹ (0, x)) (haarLiftAutHom G α⁻¹ (1, y)) ↔
      (haarGraph G (α '' S)).Adj (0, x) (1, y)
    rw [haarLiftAutHom_apply, haarLiftAutHom_apply, haarGraph_adj_zero_one, haarGraph_adj_zero_one]
    rw [← map_inv, ← map_mul]
    exact ⟨fun h ↦ ⟨α⁻¹ (x⁻¹ * y), h, by simp⟩,
      by rintro ⟨s, hs, heq⟩; simpa [← heq] using hs⟩
  · change (haarGraph G S).Adj (haarLiftAutHom G α⁻¹ (1, x)) (haarLiftAutHom G α⁻¹ (0, y)) ↔
      (haarGraph G (α '' S)).Adj (1, x) (0, y)
    rw [haarLiftAutHom_apply, haarLiftAutHom_apply, haarGraph_adj_one_zero, haarGraph_adj_one_zero]
    rw [← map_inv, ← map_mul]
    exact ⟨fun h ↦ ⟨α⁻¹ (y⁻¹ * x), h, by simp⟩,
      by rintro ⟨s, hs, heq⟩; simpa [← heq] using hs⟩
  · change (haarGraph G S).Adj (haarLiftAutHom G α⁻¹ (1, x)) (haarLiftAutHom G α⁻¹ (1, y)) ↔
      (haarGraph G (α '' S)).Adj (1, x) (1, y)
    rw [haarLiftAutHom_apply, haarLiftAutHom_apply]
    simp

/-- Pushing `haarGraph G S` forward along `haarSwap G` inverts the connection set:
`\tau(\mathrm{Haar}(G, S)) = \mathrm{Haar}(G, S⁻¹)`. -/
@[simp]
theorem permMapGraph_haarSwap {G : Type*} [Group G] (S : Set G) :
    permMapGraph (haarSwap G) (haarGraph G S) = haarGraph G S⁻¹ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [permMapGraph_adj, haarSwap_inv]
  fin_cases i <;> fin_cases j
  · change (haarGraph G S).Adj (1, x) (1, y) ↔ (haarGraph G S⁻¹).Adj (0, x) (0, y)
    simp
  · change (haarGraph G S).Adj (1, x) (0, y) ↔ (haarGraph G S⁻¹).Adj (0, x) (1, y)
    simp only [haarGraph_adj_one_zero, haarGraph_adj_zero_one, Set.mem_inv]
    have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
    rw [hinv]
  · change (haarGraph G S).Adj (0, x) (1, y) ↔ (haarGraph G S⁻¹).Adj (1, x) (0, y)
    simp only [haarGraph_adj_zero_one, haarGraph_adj_one_zero, Set.mem_inv]
    have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
    rw [hinv]
  · change (haarGraph G S).Adj (0, x) (0, y) ↔ (haarGraph G S⁻¹).Adj (1, x) (1, y)
    simp

/-- For a commutative group `A`, the inversion-swap involution `(i, x) ↦ (i + 1, x⁻¹)` on
`ZMod 2 × A`. -/
def haarInvSwap (A : Type*) [CommGroup A] : Equiv.Perm (ZMod 2 × A) where
  toFun p := (p.1 + 1, p.2⁻¹)
  invFun p := (p.1 + 1, p.2⁻¹)
  left_inv := by
    rintro ⟨i, x⟩
    exact Prod.ext (zmod_two_add_one_add_one i) (inv_inv x)
  right_inv := by
    rintro ⟨i, x⟩
    exact Prod.ext (zmod_two_add_one_add_one i) (inv_inv x)

/-- Definitional unfolding of `haarInvSwap`. -/
lemma haarInvSwap_def (A : Type*) [CommGroup A] (p : ZMod 2 × A) :
    haarInvSwap A p = (p.1 + 1, p.2⁻¹) := rfl

/-- Evaluation of `haarInvSwap A` on `(i, x)`. -/
@[simp, grind =]
theorem haarInvSwap_apply {A : Type*} [CommGroup A] (i : ZMod 2) (x : A) :
    haarInvSwap A (i, x) = (i + 1, x⁻¹) := rfl

/-- `haarInvSwap A` is its own inverse. -/
@[simp]
theorem haarInvSwap_inv (A : Type*) [CommGroup A] :
    (haarInvSwap A)⁻¹ = haarInvSwap A := rfl

/-- Group inversion `x ↦ x⁻¹` as a `MulAut A` on any commutative group `A`. -/
def commInvMulAut (A : Type*) [CommGroup A] : MulAut A :=
  MulEquiv.inv A

/-- Evaluation of `commInvMulAut A` on `x : A`. -/
@[simp, grind =]
theorem commInvMulAut_apply {A : Type*} [CommGroup A] (x : A) :
    commInvMulAut A x = x⁻¹ := rfl

/-- Factorization `haarInvSwap A = haarSwap A * haarLiftAutHom A (commInvMulAut A)`. -/
theorem haarInvSwap_eq_haarSwap_mul_liftInv (A : Type*) [CommGroup A] :
    haarInvSwap A = haarSwap A * haarLiftAutHom A (commInvMulAut A) := by
  ext ⟨i, x⟩ <;> rfl

/-- Factorization `haarInvSwap A = haarLiftAutHom A (commInvMulAut A) * haarSwap A`. -/
theorem haarInvSwap_eq_liftInv_mul_haarSwap (A : Type*) [CommGroup A] :
    haarInvSwap A = haarLiftAutHom A (commInvMulAut A) * haarSwap A := by
  ext ⟨i, x⟩ <;> rfl

/-- On any commutative group `A`, `haarInvSwap A` fixes every Haar graph `haarGraph A S`. -/
@[simp]
theorem permMapGraph_haarInvSwap {A : Type*} [CommGroup A] (S : Set A) :
    permMapGraph (haarInvSwap A) (haarGraph A S) = haarGraph A S := by
  rw [haarInvSwap_eq_haarSwap_mul_liftInv, permMapGraph_mul, permMapGraph_haarLiftAut,
    permMapGraph_haarSwap]
  congr 1
  ext x
  simp [commInvMulAut]

/-- `haarInvSwap A` as an explicit graph automorphism of `haarGraph A S` for any commutative
group `A`. -/
def haarInvSwapAut (A : Type*) [CommGroup A] (S : Set A) :
    haarGraph A S ≃g haarGraph A S where
  toEquiv := haarInvSwap A
  map_rel_iff' := by
    intro p q
    have hpq := permMapGraph_adj_apply (haarInvSwap A) (haarGraph A S) p q
    rw [permMapGraph_haarInvSwap S] at hpq
    exact hpq

/-- Evaluation of `haarInvSwapAut A S` on `(i, x)`. -/
@[simp, grind =]
theorem haarInvSwapAut_apply {A : Type*} [CommGroup A] (S : Set A) (i : ZMod 2) (x : A) :
    haarInvSwapAut A S (i, x) = (i + 1, x⁻¹) := rfl

/-- `haarInvSwap A` normalizes `haarLeftRegSubgroup A`. -/
theorem haarInvSwap_mem_normalizer (A : Type*) [CommGroup A] :
    haarInvSwap A ∈
      Subgroup.normalizer (haarLeftRegSubgroup A : Set (Equiv.Perm (ZMod 2 × A))) := by
  rw [haarInvSwap_eq_haarSwap_mul_liftInv]
  exact mul_mem haarSwap_mem_normalizer (haarLiftAut_mem_normalizer (commInvMulAut A))

end NormalizerStructure

end Papers.arxiv_2411_07652
