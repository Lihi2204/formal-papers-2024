module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Pseudocentralizer
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.GroupTheory.GroupExtension.Of.Surjective


/-!
# The Mod $r$ and Mod $p^n$ Heisenberg Groups and Pseudocentralizer Structure

Formalization of Section 4 and the first half of Section 5 of Allen–La Luz–Majewicz–Zyman
(`arXiv:2405.07080`): the mod-$r$ Heisenberg group $\mathcal{H}(r) = \mathrm{HeisenbergGroup}\;
(\mathbb{Z}/r\mathbb{Z})$ over `TauCeti.HeisenbergGroup`, its upper-triangular matrix subgroup
embedding, power/commutator/center/nilpotency-class lemmas, the projection
$q : \mathcal{H}(p^n) \to \mathcal{H}(p^{n-1})$ with kernel isomorphism
$(\mathbb{Z}/p\mathbb{Z})^3 \simeq \ker q$ for $n \ge 2$, pseudocentralizer normality and $P_\ell$
layer bijections, $|P(h)| = p|C(h)|$ and $P(h)/C(h) \cong \mathbb{Z}_p$ for non-central $h$,
the descent formulas for $|C(h)|$ and $|C(H)|$, and the diagram-chasing embedding
$P(H)/C(H) \hookrightarrow \mathbb{Z}_p^2$.

Note on coordinate convention relative to `TauCeti.HeisenbergGroup`: in `TauCeti.HeisenbergGroup R`,
`⟨x, y, z⟩` represents the upper-triangular matrix `!![1, x, z; 0, 1, y; 0, 0, 1]`, so the paper's
vector `(a₁, a₂, a₃)` corresponds to `⟨a₁, a₃, a₂⟩` (`a|₁ = a.x`, `a|₂ = a.z`, `a|₃ = a.y`).
All declarations live inside `namespace Papers.arxiv_2405_07080`.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

/-- The mod-$r$ Heisenberg group $\mathcal{H}(r)$, realized via `TauCeti.HeisenbergGroup (ZMod r)`.
Its elements `a` represent upper-triangular matrices `!![1, a.x, a.z; 0, 1, a.y; 0, 0, 1]`,
i.e., paper vector `(a.x, a.z, a.y)`. -/
abbrev ModHeisenberg (r : ℕ) := HeisenbergGroup (ZMod r)

section ModHeisenbergBasics

variable {r : ℕ}

/-- First component `a|₁` in the paper's vector notation `(a₁, a₂, a₃)`. -/
abbrev comp1 (a : ModHeisenberg r) : ZMod r := a.x

/-- Second (central) component `a|₂` in the paper's vector notation `(a₁, a₂, a₃)`. -/
abbrev comp2 (a : ModHeisenberg r) : ZMod r := a.z

/-- Third component `a|₃` in the paper's vector notation `(a₁, a₂, a₃)`. -/
abbrev comp3 (a : ModHeisenberg r) : ZMod r := a.y

/-- Paper-order vector constructor `mkVec a₁ a₂ a₃` corresponding to matrix
`!![1, a₁, a₂; 0, 1, a₃; 0, 0, 1]`. -/
abbrev mkVec (a₁ a₂ a₃ : ZMod r) : ModHeisenberg r := ⟨a₁, a₃, a₂⟩

/-- Paper commutator `[x, y] = x⁻¹ * y⁻¹ * x * y`. Note that in `ModHeisenberg r` (nilpotent of
class at most 2), this coincides with Mathlib's `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
def paperComm (x y : ModHeisenberg r) : ModHeisenberg r := x⁻¹ * y⁻¹ * x * y

/-- **Section 4 (matrix subgroup identification)**: `TauCeti.HeisenbergGroup.toMatrix` embeds
`ModHeisenberg r` onto the subgroup of unipotent upper-triangular `3 × 3` matrices over `ZMod r`
inside `GeneralLinearGroup (Fin 3) (ZMod r)`. -/
def toGL (a : ModHeisenberg r) : Matrix.GeneralLinearGroup (Fin 3) (ZMod r) where
  val := HeisenbergGroup.toMatrix a
  inv := HeisenbergGroup.toMatrix a⁻¹
  val_inv := by
    change HeisenbergGroup.toMatrix a * HeisenbergGroup.toMatrix a⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  inv_val := by
    change HeisenbergGroup.toMatrix a⁻¹ * HeisenbergGroup.toMatrix a = 1
    rw [← map_mul, inv_mul_cancel, map_one]

/-- `toGL` is an injective group homomorphism into `GL_3(ZMod r)`. -/
def toGLHom (r : ℕ) : ModHeisenberg r →* Matrix.GeneralLinearGroup (Fin 3) (ZMod r) where
  toFun := toGL
  map_one' := Units.ext (map_one HeisenbergGroup.toMatrix)
  map_mul' a b := Units.ext (map_mul HeisenbergGroup.toMatrix a b)

theorem toGLHom_injective (r : ℕ) : Function.Injective (toGLHom r) := fun _ _ h ↦
  HeisenbergGroup.toMatrix_injective (congrArg Units.val h)

/-- `ModHeisenberg r` is isomorphic to the unipotent upper-triangular subgroup of
`GL_3(ZMod r)`. -/
noncomputable def equivMatrixSubgroup (r : ℕ) :
    ModHeisenberg r ≃* (toGLHom r).range :=
  (toGLHom r).ofInjective (toGLHom_injective r)

@[simp]
theorem toGL_val (a : ModHeisenberg r) :
    (toGL a).val = HeisenbergGroup.toMatrix a := rfl

@[simp]
theorem toGLHom_apply (r : ℕ) (a : ModHeisenberg r) : toGLHom r a = toGL a := rfl

@[simp]
theorem equivMatrixSubgroup_apply (r : ℕ) (a : ModHeisenberg r) :
    (equivMatrixSubgroup r a : Matrix.GeneralLinearGroup (Fin 3) (ZMod r)) = toGL a := rfl

/-- Component formula for multiplication in `ModHeisenberg r`. -/
theorem mkVec_mul (a₁ a₂ a₃ b₁ b₂ b₃ : ZMod r) :
    mkVec a₁ a₂ a₃ * mkVec b₁ b₂ b₃ = mkVec (a₁ + b₁) (a₂ + b₂ + a₁ * b₃) (a₃ + b₃) := rfl

/-- Component formula for inversion in `ModHeisenberg r`. -/
theorem mkVec_inv (a₁ a₂ a₃ : ZMod r) :
    (mkVec a₁ a₂ a₃)⁻¹ = mkVec (-a₁) (a₁ * a₃ - a₂) (-a₃) := by
  ext <;> simp [sub_eq_add_neg, add_comm]

/-- **Lemma `known`**: power formula in `ModHeisenberg r` for all `n : ℕ`. -/
theorem pow_eq_mkVec (a : ModHeisenberg r) (n : ℕ) :
    a ^ n = mkVec ((n : ZMod r) * a.x)
      ((n : ZMod r) * a.z + (n.choose 2 : ZMod r) * (a.x * a.y)) ((n : ZMod r) * a.y) := by
  rw [HeisenbergGroup.pow_eq]
  ext <;> simp [nsmul_eq_mul]

/-- **Lemma `conmutador` (1a)**: Mathlib commutator formula in `ModHeisenberg r`. -/
theorem commutatorElement_eq_mkVec (a b : ModHeisenberg r) :
    ⁅a, b⁆ = mkVec 0 (a.x * b.y - a.y * b.x) 0 := by
  rw [HeisenbergGroup.commutatorElement_eq]
  ext <;> simp [mul_comm]

/-- **Lemma `conmutador` (1b)**: paper commutator `[a, b] = a⁻¹ * b⁻¹ * a * b` agrees with
`⁅a, b⁆` and equals `(0, a₁ b₃ - a₃ b₁, 0)`. -/
theorem paperComm_eq_mkVec (a b : ModHeisenberg r) :
    paperComm a b = mkVec 0 (a.x * b.y - a.y * b.x) 0 := by
  simp only [paperComm]
  ext <;> simp; ring

@[simp]
theorem paperComm_eq_commutatorElement (a b : ModHeisenberg r) :
    paperComm a b = ⁅a, b⁆ := by
  rw [paperComm_eq_mkVec, commutatorElement_eq_mkVec]

/-- In `ModHeisenberg r` with `r > 1`, `1 ≠ 0` in `ZMod r`. -/
private lemma one_ne_zero_zmod (hr : 1 < r) : (1 : ZMod r) ≠ 0 := by
  have : NeZero r := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_one'' hr.ne', ZMod.val_zero] at hval
  omega

/-- **Lemma `conmutador` (2)** (generalized to all `r : ℕ`):
`Z(ℋ(r)) = [ℋ(r), ℋ(r)] = zAxis = {(0, x, 0) | x ∈ ZMod r}`. -/
theorem center_eq_zAxis :
    center (ModHeisenberg r) = HeisenbergGroup.zAxis := by
  refine le_antisymm ?_ HeisenbergGroup.zAxis_le_center
  intro a ha
  rw [Subgroup.mem_center_iff] at ha
  have h1 := congrArg HeisenbergGroup.z (ha (mkVec 1 0 0))
  have h3 := congrArg HeisenbergGroup.z (ha (mkVec 0 0 1))
  simp only [HeisenbergGroup.mul_z, mul_zero, add_zero, zero_mul, one_mul, mul_one] at h1 h3
  have hx : a.x = 0 := by
    have : 0 = a.x := by linear_combination h3
    exact this.symm
  have hy : a.y = 0 := by
    have : a.y = 0 := by linear_combination h1
    exact this
  rw [HeisenbergGroup.mem_zAxis_iff]
  exact ⟨hx, hy⟩

theorem center_eq_commutator :
    center (ModHeisenberg r) = commutator (ModHeisenberg r) := by
  rw [center_eq_zAxis, HeisenbergGroup.commutator_eq_zAxis]

theorem mem_center_iff {a : ModHeisenberg r} :
    a ∈ center (ModHeisenberg r) ↔ a.x = 0 ∧ a.y = 0 := by
  rw [center_eq_zAxis, HeisenbergGroup.mem_zAxis_iff]

/-- Multiplicative isomorphism `Z(ℋ(r)) ≃* Multiplicative (ZMod r)` sending `(0, z, 0)` to `z`. -/
def centerMulEquiv (r : ℕ) : center (ModHeisenberg r) ≃* Multiplicative (ZMod r) where
  toFun g := Multiplicative.ofAdd g.1.z
  invFun z := ⟨mkVec 0 (Multiplicative.toAdd z) 0, mem_center_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv := fun ⟨_, hg⟩ ↦ Subtype.ext (HeisenbergGroup.ext
    (mem_center_iff.mp hg).1.symm (mem_center_iff.mp hg).2.symm rfl)
  right_inv _ := rfl
  map_mul' a b := by simp [HeisenbergGroup.mul_z, (mem_center_iff.mp a.2).1, ofAdd_add]

@[simp]
theorem centerMulEquiv_apply (r : ℕ) (g : center (ModHeisenberg r)) :
    centerMulEquiv r g = Multiplicative.ofAdd g.1.z := rfl

@[simp]
theorem centerMulEquiv_symm_apply (r : ℕ) (z : Multiplicative (ZMod r)) :
    ((centerMulEquiv r).symm z : ModHeisenberg r) = mkVec 0 (Multiplicative.toAdd z) 0 := rfl

/-- For every `r : ℕ`, the center `Z(ℋ(r))` is cyclic. -/
theorem center_isCyclic (r : ℕ) : IsCyclic (center (ModHeisenberg r)) := by
  refine ⟨⟨(centerMulEquiv r).symm (Multiplicative.ofAdd 1), fun g ↦ ?_⟩⟩
  have hz : ∃ k : ℤ, (k : ZMod r) = g.1.z := by
    cases r with
    | zero => exact ⟨g.1.z, rfl⟩
    | succ m => exact ⟨g.1.z.val, by simp⟩
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, (centerMulEquiv r).injective ?_⟩
  rw [map_zpow, MulEquiv.apply_symm_apply, centerMulEquiv_apply, ← ofAdd_zsmul, zsmul_one, hk]

/-- **Lemma `conmutador` (3a)**: `ModHeisenberg r` is nilpotent (of class ≤ 2). -/
instance instIsNilpotent : Group.IsNilpotent (ModHeisenberg r) := by
  refine ⟨2, Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp ?_⟩
  rw [Subgroup.lowerCentralSeries_succ_eq_bot]
  intro a ha
  have h1 : (⊤ : Subgroup (ModHeisenberg r)).lowerCentralSeries 1 ≤
      HeisenbergGroup.zAxis := by
    rw [Subgroup.top_lowerCentralSeries_one, HeisenbergGroup.commutator_eq_zAxis]
  exact HeisenbergGroup.zAxis_le_center (h1 ha)

/-- **Lemma `conmutador` (3b)**: for `r > 1`, `ModHeisenberg r` is nilpotent of class `2`. -/
theorem nilpotencyClass_eq_two (hr : 1 < r) :
    Group.nilpotencyClass (ModHeisenberg r) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      Subgroup.lowerCentralSeries_succ_eq_bot]
    intro a ha
    rw [Subgroup.top_lowerCentralSeries_one, HeisenbergGroup.commutator_eq_zAxis] at ha
    exact HeisenbergGroup.zAxis_le_center ha
  · by_contra hlt
    have hle1 : Group.nilpotencyClass (ModHeisenberg r) ≤ 1 := by omega
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      Subgroup.top_lowerCentralSeries_one, HeisenbergGroup.commutator_eq_zAxis] at hle1
    have hmem : (mkVec 0 1 0 : ModHeisenberg r) ∈ HeisenbergGroup.zAxis :=
      HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩
    rw [eq_bot_iff] at hle1
    have h0 := congrArg HeisenbergGroup.z (Subgroup.mem_bot.mp (hle1 hmem))
    exact one_ne_zero_zmod hr h0

/-- **Corollary `C` (1)**: `g ∈ C(S) ↔ ∀ a ∈ S, [a, g]|₂ = 0`. -/
theorem mem_centralizer_iff_comm_comp2_eq_zero (S : Set (ModHeisenberg r))
    {g : ModHeisenberg r} :
    g ∈ centralizer S ↔ ∀ a ∈ S, (paperComm a g).z = 0 := by
  rw [Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← commutatorElement_eq_one_iff_mul_comm, ← paperComm_eq_commutatorElement, paperComm_eq_mkVec]
  constructor
  · intro h; exact congrArg HeisenbergGroup.z h
  · intro h
    change a.x * g.y - a.y * g.x = 0 at h
    ext
    · rfl
    · rfl
    · exact h

/-- **Corollary `C` (2)**: `g ∈ C(h) ↔ [h, g]|₂ = 0`. -/
theorem mem_centralizer_singleton_iff_comm_comp2_eq_zero (h g : ModHeisenberg r) :
    g ∈ centralizer ({h} : Set (ModHeisenberg r)) ↔ (paperComm h g).z = 0 := by
  simpa using mem_centralizer_iff_comm_comp2_eq_zero ({h} : Set (ModHeisenberg r)) (g := g)

/-- **Lemma `producttosum` (1)**: `[[x, y], z] = 1`. -/
theorem comm_comm_eq_one (x y z : ModHeisenberg r) :
    paperComm (paperComm x y) z = 1 := by
  rw [paperComm_eq_commutatorElement, paperComm_eq_commutatorElement]
  exact HeisenbergGroup.commutatorElement_eq_one_of_mem_zAxis
    (HeisenbergGroup.commutatorElement_mem_zAxis x y) z

/-- **Lemma `producttosum` (2a)**: `[x, y * z] = [x, z] * [x, y]`. -/
theorem paperComm_mul_right (x y z : ModHeisenberg r) :
    paperComm x (y * z) = paperComm x z * paperComm x y := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec, paperComm_eq_mkVec]
  ext <;> simp; ring

/-- **Lemma `producttosum` (2b)**: `[x * y, z] = [x, z] * [y, z]`. -/
theorem paperComm_mul_left (x y z : ModHeisenberg r) :
    paperComm (x * y) z = paperComm x z * paperComm y z := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec, paperComm_eq_mkVec]
  ext <;> simp; ring

/-- **Lemma `producttosum` (3)**: `([x, y] * [z, w])|₂ = [x, y]|₂ + [z, w]|₂`. -/
theorem paperComm_mul_comp2 (x y z w : ModHeisenberg r) :
    (paperComm x y * paperComm z w).z = (paperComm x y).z + (paperComm z w).z := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec]
  simp

/-- **Lemma `producttosum` (4)**: `[x, y]|₂ + [x, y⁻¹]|₂ = 0`. -/
theorem paperComm_inv_comp2 (x y : ModHeisenberg r) :
    (paperComm x y).z + (paperComm x y⁻¹).z = 0 := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec]
  simp

/-- Power bilinearity for commutators on the right: `[x, y ^ k] = (0, k * [x, y]|₂, 0)`. -/
theorem paperComm_pow_right (x y : ModHeisenberg r) (k : ℕ) :
    (paperComm x (y ^ k)).z = (k : ZMod r) * (paperComm x y).z := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec, pow_eq_mkVec]
  change x.x * ((k : ZMod r) * y.y) - x.y * ((k : ZMod r) * y.x) =
    (k : ZMod r) * (x.x * y.y - x.y * y.x)
  ring

/-- Power bilinearity for commutators on the left: `[x ^ k, y] = (0, k * [x, y]|₂, 0)`. -/
theorem paperComm_pow_left (x y : ModHeisenberg r) (k : ℕ) :
    (paperComm (x ^ k) y).z = (k : ZMod r) * (paperComm x y).z := by
  rw [paperComm_eq_mkVec, paperComm_eq_mkVec, pow_eq_mkVec]
  change ((k : ZMod r) * x.x) * y.y - ((k : ZMod r) * x.y) * y.x =
    (k : ZMod r) * (x.x * y.y - x.y * y.x)
  ring

/-- Cardinality of `ModHeisenberg r` equals `r ^ 3`. -/
theorem card_modHeisenberg (r : ℕ) :
    Nat.card (ModHeisenberg r) = r ^ 3 := by
  rw [HeisenbergGroup.card_eq, Nat.card_zmod]

end ModHeisenbergBasics

section ProjectionAndSES

/-- **Definition in Lemma `short`**: the canonical projection `q : ℋ(p^n) →* ℋ(p^{n-1})` reducing
each matrix entry modulo `p^{n-1}`. -/
def heisenbergProj (p n : ℕ) : ModHeisenberg (p ^ n) →* ModHeisenberg (p ^ (n - 1)) :=
  HeisenbergGroup.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n 1)) (ZMod (p ^ (n - 1))))

theorem heisenbergProj_apply (p n : ℕ) (b : ModHeisenberg (p ^ n)) :
    heisenbergProj p n b =
      ⟨ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n 1)) _ b.x,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n 1)) _ b.y,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n 1)) _ b.z⟩ :=
  HeisenbergGroup.map_apply _ b

/-- `heisenbergProj p n` is surjective for all `p` and `n`. -/
theorem heisenbergProj_surjective (p n : ℕ) :
    Function.Surjective (heisenbergProj p n) := by
  refine HeisenbergGroup.map_surjective ?_
  exact ZMod.castHom_surjective (Nat.pow_dvd_pow p (Nat.sub_le n 1))

/-- Characterization of `ker (heisenbergProj p n)` via divisibility of integer
representatives. -/
theorem mem_ker_heisenbergProj_iff {p n : ℕ} (hp : p.Prime)
    {b : ModHeisenberg (p ^ n)} :
    b ∈ (heisenbergProj p n).ker ↔
      p ^ (n - 1) ∣ b.x.val ∧ p ^ (n - 1) ∣ b.y.val ∧ p ^ (n - 1) ∣ b.z.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.pos (n - 1)).ne'⟩
  have hcast : ∀ u : ZMod (p ^ n),
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n 1)) (ZMod (p ^ (n - 1))) u = 0 ↔
        p ^ (n - 1) ∣ u.val := by
    intro u
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  rw [MonoidHom.mem_ker, heisenbergProj_apply, HeisenbergGroup.ext_iff]
  simp only [HeisenbergGroup.one_x, HeisenbergGroup.one_y, HeisenbergGroup.one_z, hcast]

/-- Component-divisibility characterization of `ker (heisenbergProj p n)` in `ZMod (p ^ n)`. -/
theorem mem_ker_heisenbergProj_iff_exists {p n : ℕ} (hp : p.Prime)
    {b : ModHeisenberg (p ^ n)} :
    b ∈ (heisenbergProj p n).ker ↔
      (∃ c₁ : ZMod p, b.x = (p : ZMod (p ^ n)) ^ (n - 1) * (c₁.val : ZMod (p ^ n))) ∧
      (∃ c₃ : ZMod p, b.y = (p : ZMod (p ^ n)) ^ (n - 1) * (c₃.val : ZMod (p ^ n))) ∧
      (∃ c₂ : ZMod p, b.z = (p : ZMod (p ^ n)) ^ (n - 1) * (c₂.val : ZMod (p ^ n))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    refine ⟨fun _ ↦ ⟨⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩,
      ⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ ?_⟩
    rw [MonoidHom.mem_ker, heisenbergProj_apply, HeisenbergGroup.ext_iff]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpow : p ^ (n - 1) * p = p ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hcomp : ∀ u : ZMod (p ^ n), p ^ (n - 1) ∣ u.val ↔
        ∃ c : ZMod p, u = (p : ZMod (p ^ n)) ^ (n - 1) * (c.val : ZMod (p ^ n)) := by
      intro u
      have hlt_u : u.val < p ^ n := ZMod.val_lt u
      constructor
      · rintro ⟨k, hk⟩
        have hlt : k < p := by
          by_contra hge
          have hkge : p ≤ k := Nat.le_of_not_lt hge
          have h1 : p ^ n ≤ p ^ (n - 1) * k := by
            calc p ^ n = p ^ (n - 1) * p := hpow.symm
              _ ≤ p ^ (n - 1) * k := Nat.mul_le_mul_left _ hkge
          omega
        refine ⟨(k : ZMod p), ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hu := u.natCast_zmod_val
        rw [hk, Nat.cast_mul, Nat.cast_pow] at hu
        exact hu.symm
      · rintro ⟨c, hc⟩
        refine ⟨c.val, ?_⟩
        have hc' : u = ((p ^ (n - 1) * c.val : ℕ) : ZMod (p ^ n)) := by
          rw [Nat.cast_mul, Nat.cast_pow]; exact hc
        have hlt : p ^ (n - 1) * c.val < p ^ n := by
          calc p ^ (n - 1) * c.val < p ^ (n - 1) * p :=
                Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (pow_pos hp.pos _)
            _ = p ^ n := hpow
        rw [hc', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [mem_ker_heisenbergProj_iff hp, hcomp, hcomp, hcomp]

/-- Cardinality of `(heisenbergProj p n).ker` equals `p ^ 3` for any prime `p` and `n ≥ 1`. -/
theorem card_ker_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card ↥(heisenbergProj p n).ker = p ^ 3 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.pos (n - 1)).ne'⟩
  have heq : Nat.card (ModHeisenberg (p ^ n)) =
      Nat.card ↥(heisenbergProj p n).ker * Nat.card (ModHeisenberg (p ^ (n - 1))) := by
    have hidx := Subgroup.card_mul_index (heisenbergProj p n).ker
    have hiso := QuotientGroup.quotientKerEquivOfSurjective (heisenbergProj p n)
      (heisenbergProj_surjective p n)
    have hidx_eq : (heisenbergProj p n).ker.index = Nat.card (ModHeisenberg (p ^ (n - 1))) := by
      rw [Subgroup.index_eq_card, Nat.card_congr hiso.toEquiv]
    rw [hidx_eq] at hidx
    exact hidx.symm
  rw [card_modHeisenberg, card_modHeisenberg] at heq
  have hpow : (p ^ n) ^ 3 = p ^ 3 * (p ^ (n - 1)) ^ 3 := by
    calc (p ^ n) ^ 3 = (p * p ^ (n - 1)) ^ 3 := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
      _ = p ^ 3 * (p ^ (n - 1)) ^ 3 := by ring
  rw [hpow] at heq
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos hp.pos _) 3) heq.symm

/-- Inclusion `f : (ZMod p)³ →* ℋ(p^n)` from Lemma `short`, sending `(a₁, a₂, a₃)` to
`(a₁ p^{n-1}, a₂ p^{n-1}, a₃ p^{n-1})`. This is a group homomorphism when `n ≥ 2` (so that
`2(n-1) ≥ n` and cross-terms vanish mod `p^n`). -/
def heisenbergKernelIncl {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    Multiplicative (ZMod p × ZMod p × ZMod p) →* ModHeisenberg (p ^ n) where
  toFun a :=
    let v := Multiplicative.toAdd a
    mkVec ((v.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
      ((v.2.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
      ((v.2.2.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
  map_one' := by
    have : NeZero p := ⟨hp.ne_zero⟩
    ext <;> simp [ZMod.val_zero]
  map_mul' a b := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
    let u := Multiplicative.toAdd a
    let v := Multiplicative.toAdd b
    have hzero : (p : ZMod (p ^ n)) ^ (n - 1) * (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
      rw [← pow_add, show (n - 1) + (n - 1) = n + (n - 2) by omega, pow_add, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    have hadd : ∀ x y : ZMod p,
        ((x + y).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) =
          (x.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) +
          (y.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
      intro x y
      obtain ⟨q, hq⟩ : ∃ q, x.val + y.val = p * q + (x + y).val := by
        refine ⟨(x.val + y.val) / p, ?_⟩
        have := Nat.div_add_mod (x.val + y.val) p
        rw [ZMod.val_add]
        exact this.symm
      have hdiv : (p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), ← Nat.cast_pow,
          ZMod.natCast_self]
      calc ((x + y).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)
          = ((x + y).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) +
              ((p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) * (q : ZMod (p ^ n)) := by
              rw [hdiv, zero_mul, add_zero]
        _ = ((p * q + (x + y).val : ℕ) : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
              push_cast; ring
        _ = ((x.val + y.val : ℕ) : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
              rw [← hq]
        _ = (x.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) +
              (y.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
              push_cast; ring
    ext
    · simpa [mkVec_mul] using hadd u.1 v.1
    · simpa [mkVec_mul] using hadd u.2.2 v.2.2
    · change ((u.2.1 + v.2.1).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) =
        (u.2.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) +
        (v.2.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) +
        ((u.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) *
        ((v.2.2.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
      have hmul0 : ((u.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) *
          ((v.2.2.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) = 0 := by
        calc _ = (u.1.val : ZMod (p ^ n)) * (v.2.2.val : ZMod (p ^ n)) *
              ((p : ZMod (p ^ n)) ^ (n - 1) * (p : ZMod (p ^ n)) ^ (n - 1)) := by ring
          _ = 0 := by rw [hzero, mul_zero]
      rw [hmul0, add_zero]
      exact hadd u.2.1 v.2.1

theorem heisenbergKernelIncl_injective {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    Function.Injective (heisenbergKernelIncl hp hn) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcomp_inj : ∀ u v : ZMod p,
      (u.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) =
        (v.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) → u = v := by
    intro u v heq
    have hnat : u.val * p ^ (n - 1) = v.val * p ^ (n - 1) := by
      have h1 : ((u.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)).val =
          ((v.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)).val := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
        exact congrArg ZMod.val heq
      have hlt_u : u.val * p ^ (n - 1) < p ^ n := by
        calc u.val * p ^ (n - 1) < p * p ^ (n - 1) :=
              Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (pow_pos hp.pos _)
          _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hlt_v : v.val * p ^ (n - 1) < p ^ n := by
        calc v.val * p ^ (n - 1) < p * p ^ (n - 1) :=
              Nat.mul_lt_mul_of_pos_right (ZMod.val_lt v) (pow_pos hp.pos _)
          _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_u, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_v] at h1
      exact h1
    have hval_eq : u.val = v.val := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hnat
    exact ZMod.val_injective p hval_eq
  intro a b heq
  apply Multiplicative.toAdd.injective
  have hx := hcomp_inj _ _ (congrArg HeisenbergGroup.x heq)
  have hy := hcomp_inj _ _ (congrArg HeisenbergGroup.y heq)
  have hz := hcomp_inj _ _ (congrArg HeisenbergGroup.z heq)
  ext <;> assumption

theorem heisenbergKernelIncl_range {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (heisenbergKernelIncl hp hn).range = (heisenbergProj p n).ker := by
  ext b
  rw [MonoidHom.mem_range, mem_ker_heisenbergProj_iff_exists hp]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨(Multiplicative.toAdd a).1, ?_⟩, ⟨(Multiplicative.toAdd a).2.2, ?_⟩,
      ⟨(Multiplicative.toAdd a).2.1, ?_⟩⟩ <;> simp [heisenbergKernelIncl, mul_comm]
  · rintro ⟨⟨c₁, hx⟩, ⟨c₃, hy⟩, ⟨c₂, hz⟩⟩
    refine ⟨Multiplicative.ofAdd (c₁, c₂, c₃), ?_⟩
    ext <;> simp [heisenbergKernelIncl, hx, hy, hz, mul_comm]

/-- **Lemma `short` (repaired for `n ≥ 2`)**: short exact sequence of groups
`1 → (ZMod p)³ → ℋ(p^n) → ℋ(p^{n-1}) → 1` for any prime `p` and `n ≥ 2`. (For `n = 1`, no
such `GroupExtension` exists because `(ZMod p)³` is abelian while `ℋ(p)` is non-abelian of
the same order `p³`; see `Errata.lean`.) -/
def heisenbergExtension {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    GroupExtension (Multiplicative (ZMod p × ZMod p × ZMod p))
      (ModHeisenberg (p ^ n)) (ModHeisenberg (p ^ (n - 1))) where
  inl := heisenbergKernelIncl hp hn
  rightHom := heisenbergProj p n
  inl_injective := heisenbergKernelIncl_injective hp hn
  range_inl_eq_ker_rightHom := heisenbergKernelIncl_range hp hn
  rightHom_surjective := heisenbergProj_surjective p n

/-- **Corollary `P` (1)**: for `S ⊆ ℋ(p^n)`, `g ∈ P(S)` iff for every `a ∈ S` there exists
`0 ≤ k < p` such that `[a, g]|₂ = k * p^{n-1}` in `ZMod (p^n)`. -/
theorem mem_pseudocentralizer_heisenberg_iff {p n : ℕ} (hp : p.Prime)
    (S : Set (ModHeisenberg (p ^ n))) {g : ModHeisenberg (p ^ n)} :
    g ∈ Subgroup.pseudocentralizer (heisenbergProj p n) S ↔
      ∀ a ∈ S, ∃ k : ℕ, k < p ∧
        (paperComm a g).z = ((k * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  rw [Subgroup.mem_pseudocentralizer_iff_commutator_mem_ker]
  refine forall₂_congr fun a _ ↦ ?_
  change paperComm a g ∈ (heisenbergProj p n).ker ↔ _
  rw [mem_ker_heisenbergProj_iff_exists hp, paperComm_eq_mkVec]
  constructor
  · rintro ⟨_, _, ⟨c₂, hc₂⟩⟩
    refine ⟨c₂.val, ZMod.val_lt c₂, ?_⟩
    change (mkVec 0 (a.x * g.y - a.y * g.x) 0).z = _ at hc₂ ⊢
    rw [hc₂, mul_comm]
    push_cast; rfl
  · rintro ⟨k, hkp, hk⟩
    refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨(k : ZMod p), ?_⟩⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
    change (mkVec 0 (a.x * g.y - a.y * g.x) 0).z = _ at hk ⊢
    rw [hk, mul_comm]
    push_cast; rfl

/-- **Corollary `P` (2)**: for `h, g ∈ ℋ(p^n)`, `g ∈ P(h)` iff there exists `0 ≤ k < p` such that
`[h, g]|₂ = k * p^{n-1}`. -/
theorem mem_pseudocentralizer_singleton_heisenberg_iff {p n : ℕ} (hp : p.Prime)
    (h g : ModHeisenberg (p ^ n)) :
    g ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n))) ↔
      ∃ k : ℕ, k < p ∧
        (paperComm h g).z = ((k * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  simpa using mem_pseudocentralizer_heisenberg_iff hp ({h} : Set _) (g := g)

end ProjectionAndSES

section Section5Part1

/-- **Lemma `CnormalinP` (and stronger statement in remark)**: for any `S ⊆ ℋ(r)`, `C(S)` is
normal in `ℋ(r)`, hence normal in `P(S)`. -/
theorem normal_centralizer_heisenberg {r : ℕ} (S : Set (ModHeisenberg r)) :
    (centralizer S).Normal := by
  refine ⟨fun c hc g ↦ ?_⟩
  rw [mem_centralizer_iff_comm_comp2_eq_zero] at hc ⊢
  intro a ha
  have h1 := paperComm_eq_mkVec a (g * c * g⁻¹)
  have h2 := hc a ha
  rw [paperComm_eq_mkVec] at h2
  simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
    HeisenbergGroup.inv_y] at h1
  have hxy : a.x * (g.y + c.y + -g.y) - a.y * (g.x + c.x + -g.x) = a.x * c.y - a.y * c.x := by
    ring
  rw [h1]
  change (a.x * (g.y + c.y + -g.y) - a.y * (g.x + c.x + -g.x)) = 0
  rw [hxy]
  exact h2

theorem normal_centralizer_in_pseudocentralizer {p n : ℕ}
    (S : Set (ModHeisenberg (p ^ n))) :
    ((centralizer S).subgroupOf
      (Subgroup.pseudocentralizer (heisenbergProj p n) S)).Normal := by
  have : (centralizer S).Normal := normal_centralizer_heisenberg S
  infer_instance

/-- **Notation**: non-central subset `S† = S \ Z(ℋ(p^n))`. -/
def nonCentral {r : ℕ} (S : Set (ModHeisenberg r)) : Set (ModHeisenberg r) :=
  S \ (center (ModHeisenberg r) : Set (ModHeisenberg r))

theorem mem_nonCentral_iff {r : ℕ} {S : Set (ModHeisenberg r)} {x : ModHeisenberg r} :
    x ∈ nonCentral S ↔ x ∈ S ∧ x ∉ center (ModHeisenberg r) := Iff.rfl

/-- Unit part `r` in the `p`-adic factored decomposition `u = r * p ^ k` of `u : ZMod (p ^ n)`,
returning `0` when `u = 0`. -/
def zmodPartR {p n : ℕ} (u : ZMod (p ^ n)) : ℕ :=
  if u = 0 then 0 else ordCompl[p] u.val

/-- Exponent `k` of `p` in the `p`-adic factored decomposition `u = r * p ^ k` of
`u : ZMod (p ^ n)`, returning `n` when `u = 0`. -/
def zmodPartK {p n : ℕ} (u : ZMod (p ^ n)) : ℕ :=
  if u = 0 then n else u.val.factorization p

theorem zmodPartR_def {p n : ℕ} (u : ZMod (p ^ n)) :
    zmodPartR u = if u = 0 then 0 else ordCompl[p] u.val := rfl

@[simp]
theorem zmodPartR_zero {p n : ℕ} : zmodPartR (0 : ZMod (p ^ n)) = 0 := by simp [zmodPartR]

theorem zmodPartR_of_ne_zero {p n : ℕ} {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    zmodPartR u = ordCompl[p] u.val := by simp [zmodPartR, hu]

theorem zmodPartK_def {p n : ℕ} (u : ZMod (p ^ n)) :
    zmodPartK u = if u = 0 then n else u.val.factorization p := rfl

@[simp]
theorem zmodPartK_zero {p n : ℕ} : zmodPartK (0 : ZMod (p ^ n)) = n := by simp [zmodPartK]

theorem zmodPartK_of_ne_zero {p n : ℕ} {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    zmodPartK u = u.val.factorization p := by simp [zmodPartK, hu]

theorem zmod_factored {p n : ℕ} (hp : p.Prime) (u : ZMod (p ^ n)) :
    u = (zmodPartR u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK u) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hu : u = 0
  · simp [zmodPartR, hu]
  · simp only [zmodPartR, zmodPartK, hu, ↓reduceIte]
    have hmul : ordCompl[p] u.val * p ^ (u.val.factorization p) = u.val := by
      rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self u.val p
    have hcast : ((ordCompl[p] u.val : ℕ) : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (u.val.factorization p) = u := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hmul, ZMod.natCast_zmod_val]
    exact hcast.symm

theorem zmodPartK_lt {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    zmodPartK u < n := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  simp only [zmodPartK, hu, ↓reduceIte]
  have hu0 : u.val ≠ 0 := fun h ↦ hu (by rw [← u.natCast_zmod_val, h, Nat.cast_zero])
  have hlt : u.val < p ^ n := ZMod.val_lt u
  by_contra hge
  have hle : n ≤ u.val.factorization p := Nat.le_of_not_lt hge
  have hdvd : p ^ n ∣ u.val :=
    dvd_trans (Nat.pow_dvd_pow p hle) (Nat.ordProj_dvd u.val p)
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd) (not_le_of_gt hlt)

theorem zmodPartK_le {p n : ℕ} (hp : p.Prime) (u : ZMod (p ^ n)) :
    zmodPartK u ≤ n := by
  by_cases hu : u = 0
  · simp [zmodPartK, hu]
  · exact (zmodPartK_lt hp hu).le

theorem zmodPartR_pos {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    0 < zmodPartR u := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  simp only [zmodPartR, hu, ↓reduceIte]
  have hu0 : u.val ≠ 0 := fun h ↦ hu (by rw [← u.natCast_zmod_val, h, Nat.cast_zero])
  exact Nat.ordCompl_pos p hu0

theorem zmodPartR_lt {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    zmodPartR u < p ^ n := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  simp only [zmodPartR, hu, ↓reduceIte]
  exact lt_of_le_of_lt (Nat.ordCompl_le u.val p) (ZMod.val_lt u)

theorem not_dvd_zmodPartR {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    ¬ p ∣ zmodPartR u := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  simp only [zmodPartR, hu, ↓reduceIte]
  have hu0 : u.val ≠ 0 := fun h ↦ hu (by rw [← u.natCast_zmod_val, h, Nat.cast_zero])
  exact Nat.not_dvd_ordCompl hp hu0

theorem isUnit_zmodPartR {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {u : ZMod (p ^ n)} (hu : u ≠ 0) :
    IsUnit (zmodPartR u : ZMod (p ^ n)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hn).mpr (not_dvd_zmodPartR hp hu)

theorem zmodPartR_eq_zero_iff {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} :
    zmodPartR u = 0 ↔ u = 0 := by
  constructor
  · intro h; by_contra hu; exact (zmodPartR_pos hp hu).ne' h
  · intro h; simp [zmodPartR, h]

theorem zmodPartK_eq_n_iff {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} :
    zmodPartK u = n ↔ u = 0 := by
  constructor
  · intro h; by_contra hu; exact (zmodPartK_lt hp hu).ne h
  · intro h; simp [zmodPartK, h]

theorem pow_dvd_val_of_zmodPartK_ge {p n k : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)}
    (hk : k ≤ zmodPartK u) : p ^ k ∣ u.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu0 : u.val ≠ 0 := fun h ↦ hu (by rw [← u.natCast_zmod_val, h, Nat.cast_zero])
    rw [zmodPartK_of_ne_zero hu] at hk
    exact (hp.pow_dvd_iff_le_factorization hu0).mpr hk

theorem zmodPartK_unique {p n : ℕ} (hp : p.Prime) {u : ZMod (p ^ n)} (hu : u ≠ 0)
    {r₀ k₀ : ℕ} (hk₀ : k₀ < n) (hr₀ : ¬ p ∣ r₀)
    (heq : u = (r₀ : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k₀) : zmodPartK u = k₀ := by
  have hcast : ((zmodPartR u * p ^ zmodPartK u : ℕ) : ZMod (p ^ n)) =
      ((r₀ * p ^ k₀ : ℕ) : ZMod (p ^ n)) := by
    push_cast; exact (zmod_factored hp u).symm.trans heq
  have hmod : ∀ k₁ k₂ r₁ r₂ : ℕ, k₁ < k₂ → k₂ < n → ¬ p ∣ r₁ →
      ((r₁ * p ^ k₁ : ℕ) : ZMod (p ^ n)) = ((r₂ * p ^ k₂ : ℕ) : ZMod (p ^ n)) → False := by
    intro k₁ k₂ r₁ r₂ h12 h2n hr1 heq'
    have : NeZero (p ^ (k₁ + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    have hc := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega)) (ZMod (p ^ (k₁ + 1)))) heq'
    rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) r₂), ZMod.natCast_eq_zero_iff,
      pow_succ'] at hc
    exact hr1 ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k₁)).mp hc)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmod _ _ _ _ hlt hk₀ (not_dvd_zmodPartR hp hu) hcast
  · exact hmod _ _ _ _ hgt (zmodPartK_lt hp hu) hr₀ hcast.symm

/-- Helper: `(a : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) =
`((a % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n))`. -/
private lemma natCast_mul_pow_pred_eq_mod {p n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (a : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) =
      ((a % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  have hzero_pn : (p : ZMod (p ^ n)) ^ n = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  calc (a : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)
      = ((p * (a / p) + a % p : ℕ) : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
        rw [Nat.div_add_mod]
    _ = (a / p : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) +
        (a % p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
        push_cast; ring
    _ = (a / p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ n +
        ((a % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
        rw [← pow_succ', Nat.sub_add_cancel hn, Nat.cast_mul, Nat.cast_pow]
    _ = ((a % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
        rw [hzero_pn, mul_zero, zero_add]

/-- **Lemma `PnoC` (for `h ∈ ℋ(p^n)` with `n ≥ 1`)**: `P(h) = C(h) ↔ h ∈ Z(ℋ(p^n))`. -/
theorem pseudocentralizer_eq_centralizer_singleton_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : ModHeisenberg (p ^ n)) :
    Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _) = centralizer ({h} : Set _) ↔
      h ∈ center (ModHeisenberg (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  constructor
  · intro heq
    by_contra hnc
    rw [mem_center_iff, not_and_or] at hnc
    rcases hnc with hx0 | hy0
    · let k := zmodPartK h.x
      have hk_lt : k < n := zmodPartK_lt hp hx0
      have hx := zmod_factored hp h.x
      let g : ModHeisenberg (p ^ n) := mkVec 0 0 ((p : ZMod (p ^ n)) ^ (n - k - 1))
      have hgP : g ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _) := by
        rw [mem_pseudocentralizer_singleton_heisenberg_iff hp]
        refine ⟨(zmodPartR h.x) % p, Nat.mod_lt _ hp.pos, ?_⟩
        rw [paperComm_eq_mkVec]
        change h.x * (p : ZMod (p ^ n)) ^ (n - k - 1) - h.y * 0 =
          ((zmodPartR h.x % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n))
        rw [mul_zero, sub_zero]
        conv_lhs => rw [hx]
        rw [mul_assoc, ← pow_add, show zmodPartK h.x + (n - k - 1) = n - 1 by omega]
        exact natCast_mul_pow_pred_eq_mod hn (zmodPartR h.x)
      have hgC : g ∈ centralizer ({h} : Set _) := heq ▸ hgP
      rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hgC
      change h.x * (p : ZMod (p ^ n)) ^ (n - k - 1) - h.y * 0 = 0 at hgC
      rw [mul_zero, sub_zero] at hgC
      conv_lhs at hgC => rw [hx]
      rw [mul_assoc, ← pow_add, show zmodPartK h.x + (n - k - 1) = n - 1 by omega] at hgC
      have hu : IsUnit (zmodPartR h.x : ZMod (p ^ n)) := isUnit_zmodPartR hp hn hx0
      have hpow0 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := hu.mul_right_eq_zero.mp hgC
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hpow0
      have hle := Nat.le_of_dvd (pow_pos hp.pos (n - 1)) hpow0
      have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    · let k := zmodPartK h.y
      have hk_lt : k < n := zmodPartK_lt hp hy0
      have hy := zmod_factored hp h.y
      let g : ModHeisenberg (p ^ n) := mkVec ((p : ZMod (p ^ n)) ^ (n - k - 1)) 0 0
      have hgP : g ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _) := by
        rw [mem_pseudocentralizer_singleton_heisenberg_iff hp]
        refine ⟨(p - zmodPartR h.y % p) % p, Nat.mod_lt _ hp.pos, ?_⟩
        rw [paperComm_eq_mkVec]
        change h.x * 0 - h.y * (p : ZMod (p ^ n)) ^ (n - k - 1) =
          (((p - zmodPartR h.y % p) % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n))
        rw [mul_zero, zero_sub]
        have hlhs : -(h.y * (p : ZMod (p ^ n)) ^ (n - k - 1)) =
            -((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) := by
          conv_lhs => rw [hy]
          rw [mul_assoc, ← pow_add, show zmodPartK h.y + (n - k - 1) = n - 1 by omega]
        rw [hlhs, natCast_mul_pow_pred_eq_mod hn (zmodPartR h.y)]
        have hmod_lt : zmodPartR h.y % p < p := Nat.mod_lt _ hp.pos
        have hdvd : p ∣ (p - zmodPartR h.y % p) % p + zmodPartR h.y % p := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.sub_add_cancel hmod_lt.le,
            Nat.mod_self]
        obtain ⟨q, hq⟩ := hdvd
        have hcast_sum : (((p - zmodPartR h.y % p) % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) +
            ((zmodPartR h.y % p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
          rw [← Nat.cast_add, ← Nat.add_mul, hq, ZMod.natCast_eq_zero_iff]
          exact ⟨q, by rw [mul_comm, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]⟩
        exact neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hcast_sum)
      have hgC : g ∈ centralizer ({h} : Set _) := heq ▸ hgP
      rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hgC
      change h.x * 0 - h.y * (p : ZMod (p ^ n)) ^ (n - k - 1) = 0 at hgC
      rw [mul_zero, zero_sub, neg_eq_zero] at hgC
      conv_lhs at hgC => rw [hy]
      rw [mul_assoc, ← pow_add, show zmodPartK h.y + (n - k - 1) = n - 1 by omega] at hgC
      have hu : IsUnit (zmodPartR h.y : ZMod (p ^ n)) := isUnit_zmodPartR hp hn hy0
      have hpow0 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := hu.mul_right_eq_zero.mp hgC
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hpow0
      have hle := Nat.le_of_dvd (pow_pos hp.pos (n - 1)) hpow0
      have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
  · intro hc
    refine le_antisymm ?_ (Subgroup.centralizer_le_pseudocentralizer _ _)
    intro g _
    rw [Subgroup.mem_centralizer_iff]
    rintro s rfl
    exact ((Subgroup.mem_center_iff.mp hc) g).symm

/-- **Lemma `l:P(H)=P(SN)`**: if `H = ⟨S⟩`, then `P(H) = P(S†)` and `C(H) = C(S†)`. -/
theorem pseudocentralizer_closure_eq_nonCentral {p n : ℕ} {S : Set (ModHeisenberg (p ^ n))} :
    Subgroup.pseudocentralizer (heisenbergProj p n) (closure S : Subgroup _) =
      Subgroup.pseudocentralizer (heisenbergProj p n) (nonCentral S) := by
  rw [Subgroup.pseudocentralizer_closure]
  ext g
  simp only [Subgroup.mem_pseudocentralizer_iff, nonCentral, Set.mem_sdiff, SetLike.mem_coe]
  constructor
  · intro h s hs; exact h s hs.1
  · intro h s hs
    by_cases hsc : s ∈ center (ModHeisenberg (p ^ n))
    · have hcomm : s * g = g * s := ((Subgroup.mem_center_iff.mp hsc) g).symm
      rw [← map_mul, hcomm, map_mul]
    · exact h s ⟨hs, hsc⟩

theorem centralizer_closure_eq_nonCentral {r : ℕ} (S : Set (ModHeisenberg r)) :
    centralizer (closure S : Subgroup (ModHeisenberg r)) = centralizer (nonCentral S) := by
  rw [Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_centralizer_iff, nonCentral, Set.mem_sdiff, SetLike.mem_coe]
  constructor
  · intro h s hs; exact h s hs.1
  · intro h s hs
    by_cases hsc : s ∈ center (ModHeisenberg r)
    · exact ((Subgroup.mem_center_iff.mp hsc) g).symm
    · exact h s ⟨hs, hsc⟩

/-- **Notation `P_ℓ(h)`**: the `ℓ`-th pseudocentralizer layer
`{g ∈ ℋ(p^n) | [h, g]|₂ = ℓ * p^{n-1}}` for `ℓ : ℕ`. -/
def pLayer (p n : ℕ) (h : ModHeisenberg (p ^ n)) (l : ℕ) : Set (ModHeisenberg (p ^ n)) :=
  {g : ModHeisenberg (p ^ n) |
    (paperComm h g).z = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n))}

theorem mem_pLayer_iff {p n : ℕ} {h g : ModHeisenberg (p ^ n)} {l : ℕ} :
    g ∈ pLayer p n h l ↔ (paperComm h g).z = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := Iff.rfl

theorem pLayer_zero_eq_centralizer {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    pLayer p n h 0 = (centralizer ({h} : Set (ModHeisenberg (p ^ n))) : Set _) := by
  ext g
  simp [pLayer, mem_centralizer_singleton_iff_comm_comp2_eq_zero]

theorem pLayer_subset_pseudocentralizer {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) {l : ℕ} (hl : l < p) :
    pLayer p n h l ⊆ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _) := by
  intro g hg
  change g ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _)
  rw [mem_pseudocentralizer_singleton_heisenberg_iff hp]
  exact ⟨l, hl, hg⟩

theorem pLayer_pairwise_disjoint {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : ModHeisenberg (p ^ n)) :
    Pairwise fun l₁ l₂ : Fin p ↦ Disjoint (pLayer p n h l₁) (pLayer p n h l₂) := by
  intro l₁ l₂ hne
  rw [Set.disjoint_left]
  intro g hg1 hg2
  apply hne
  have heq : ((l₁.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
      ((l₂.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := hg1.symm.trans hg2
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have h1 : l₁.val * p ^ (n - 1) < p ^ n := by
    calc l₁.val * p ^ (n - 1) < p * p ^ (n - 1) := Nat.mul_lt_mul_of_pos_right l₁.isLt
          (pow_pos hp.pos _)
      _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : l₂.val * p ^ (n - 1) < p ^ n := by
    calc l₂.val * p ^ (n - 1) < p * p ^ (n - 1) := Nat.mul_lt_mul_of_pos_right l₂.isLt
          (pow_pos hp.pos _)
      _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hv)

theorem pseudocentralizer_eq_iUnion_pLayer {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) :
    (Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _) : Set _) =
      ⋃ l : Fin p, pLayer p n h l := by
  ext g
  simp only [SetLike.mem_coe, mem_pseudocentralizer_singleton_heisenberg_iff hp,
    Set.mem_iUnion, mem_pLayer_iff]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, hk⟩, heq⟩, fun ⟨l, heq⟩ ↦ ⟨l.val, l.isLt, heq⟩⟩

theorem zmod_mul_inv_shift {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {u : ZMod (p ^ n)} (hu : u ≠ 0) (l : ℕ) :
    u * ((zmodPartR u : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - zmodPartK u - 1)) = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  have hk_lt : zmodPartK u < n := zmodPartK_lt hp hu
  have hr_mul : (zmodPartR u : ZMod (p ^ n)) * (zmodPartR u : ZMod (p ^ n))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_zmodPartR hp hn hu)
  have hfac := zmod_factored hp u
  calc u * ((zmodPartR u : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (n - zmodPartK u - 1))
      = ((zmodPartR u : ZMod (p ^ n)) * (zmodPartR u : ZMod (p ^ n))⁻¹) * (l : ZMod (p ^ n)) *
          ((p : ZMod (p ^ n)) ^ zmodPartK u * (p : ZMod (p ^ n)) ^ (n - zmodPartK u - 1)) := by
          nth_rw 1 [hfac]
          ring
    _ = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
          rw [hr_mul, ← pow_add, show zmodPartK u + (n - zmodPartK u - 1) = n - 1 by omega]
          push_cast; ring

/-- Explicit bijection `C(h) ≃ pLayer p n h l` constructed in Theorem `lo2` and Lemma `pForm`:
shifting component `a₃` (when `h.x ≠ 0`) or `a₁` (when `h.y ≠ 0`) by `± r⁻¹ * l * p^{n-k-1}`. -/
noncomputable def pLayerEquivCentralizer {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) (l : ℕ) :
    centralizer ({h} : Set (ModHeisenberg (p ^ n))) ≃ pLayer p n h l := by
  classical
  have hnot : h.x ≠ 0 ∨ h.y ≠ 0 := by
    rw [mem_center_iff, not_and_or] at hnc; exact hnc
  by_cases hx0 : h.x ≠ 0
  · let shift : ZMod (p ^ n) := (zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - zmodPartK h.x - 1)
    have hmul : h.x * shift = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) :=
      zmod_mul_inv_shift hp hn hx0 l
    refine
      { toFun := fun a ↦ ⟨mkVec a.1.x a.1.z (a.1.y + shift), by
          have ha := (mem_centralizer_singleton_iff_comm_comp2_eq_zero h a.1).mp a.2
          rw [paperComm_eq_mkVec] at ha
          rw [mem_pLayer_iff, paperComm_eq_mkVec]
          change h.x * (a.1.y + shift) - h.y * a.1.x = _
          have h0 : h.x * a.1.y - h.y * a.1.x = 0 := ha
          linear_combination h0 + hmul⟩
        invFun := fun y ↦ ⟨mkVec y.1.x y.1.z (y.1.y - shift), by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change h.x * (y.1.y - shift) - h.y * y.1.x = 0
          have hy := y.2
          rw [mem_pLayer_iff, paperComm_eq_mkVec] at hy
          change h.x * y.1.y - h.y * y.1.x = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) at hy
          linear_combination hy - hmul⟩
        left_inv := fun a ↦ Subtype.ext (by ext <;> simp)
        right_inv := fun y ↦ Subtype.ext (by ext <;> simp) }
  · have hy0 : h.y ≠ 0 := hnot.resolve_left hx0
    let shift : ZMod (p ^ n) := (zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - zmodPartK h.y - 1)
    have hmul : h.y * shift = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) :=
      zmod_mul_inv_shift hp hn hy0 l
    refine
      { toFun := fun a ↦ ⟨mkVec (a.1.x - shift) a.1.z a.1.y, by
          have ha := (mem_centralizer_singleton_iff_comm_comp2_eq_zero h a.1).mp a.2
          rw [paperComm_eq_mkVec] at ha
          rw [mem_pLayer_iff, paperComm_eq_mkVec]
          change h.x * a.1.y - h.y * (a.1.x - shift) = _
          have h0 : h.x * a.1.y - h.y * a.1.x = 0 := ha
          linear_combination h0 + hmul⟩
        invFun := fun y ↦ ⟨mkVec (y.1.x + shift) y.1.z y.1.y, by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change h.x * y.1.y - h.y * (y.1.x + shift) = 0
          have hy := y.2
          rw [mem_pLayer_iff, paperComm_eq_mkVec] at hy
          change h.x * y.1.y - h.y * y.1.x = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) at hy
          linear_combination hy - hmul⟩
        left_inv := fun a ↦ Subtype.ext (by ext <;> simp)
        right_inv := fun y ↦ Subtype.ext (by ext <;> simp) }

/-- **Theorem `lo2` (cardinality part)**: for non-central `h ∈ ℋ(p^n)`,
`|P(h)| = p * |C(h)|`. -/
theorem card_pseudocentralizer_singleton_of_not_mem_center {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _)) =
      p * Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n)))
  let φ : P → Fin p := fun g ↦
    ⟨((paperComm h g.1).z.val / p ^ (n - 1)) % p, Nat.mod_lt _ hp.pos⟩
  have hfiber : ∀ l : Fin p, {g : P // φ g = l} ≃ pLayer p n h l.val := fun l ↦
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g.1, by
        rw [mem_pLayer_iff]
        obtain ⟨k, hkp, hk⟩ := (mem_pseudocentralizer_singleton_heisenberg_iff hp h g.1).mp g.2
        have hlt : k * p ^ (n - 1) < p ^ n := by
          calc k * p ^ (n - 1) < p * p ^ (n - 1) :=
                Nat.mul_lt_mul_of_pos_right hkp (pow_pos hp.pos _)
            _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        have hval : (paperComm h g.1).z.val = k * p ^ (n - 1) := by
          rw [hk, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hlval : k = l.val := by
          have := congrArg Fin.val hg
          change ((paperComm h g.1).z.val / p ^ (n - 1)) % p = l.val at this
          rw [hval, Nat.mul_div_cancel _ (pow_pos hp.pos _), Nat.mod_eq_of_lt hkp] at this
          exact this
        rw [hk, hlval]⟩
      invFun := fun y ↦ ⟨⟨y.1, pLayer_subset_pseudocentralizer hp h l.isLt y.2⟩, by
        apply Fin.ext
        change ((paperComm h y.1).z.val / p ^ (n - 1)) % p = l.val
        have hy : (paperComm h y.1).z = ((l.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := y.2
        have hlt : l.val * p ^ (n - 1) < p ^ n := by
          calc l.val * p ^ (n - 1) < p * p ^ (n - 1) :=
                Nat.mul_lt_mul_of_pos_right l.isLt (pow_pos hp.pos _)
            _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [hy, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.mul_div_cancel _ (pow_pos hp.pos _), Nat.mod_eq_of_lt l.isLt]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hbij : P ≃ (l : Fin p) × pLayer p n h l.val :=
    (Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaCongrRight hfiber)
  rw [show Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _)) =
      Nat.card P from rfl, Nat.card_congr hbij, Nat.card_sigma]
  have hconst : ∀ l : Fin p, Nat.card (pLayer p n h l.val) =
      Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) := fun l ↦
    (Nat.card_congr (pLayerEquivCentralizer hp hn hnc l.val)).symm
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Theorem `lo2` (quotient isomorphism)**: for non-central `h ∈ ℋ(p^n)`,
`P(h) / C(h) ≃* Multiplicative (ZMod p)`. -/
noncomputable def pseudocentralizerQuotientCentralizerMulEquiv {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer ({h} : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    (P ⧸ C) ≃* Multiplicative (ZMod p) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n)))
  let C := (centralizer ({h} : Set (ModHeisenberg (p ^ n)))).subgroupOf P
  have : C.Normal := normal_centralizer_in_pseudocentralizer _
  have hcard : Nat.card (P ⧸ C) = p := by
    have hmul := Subgroup.card_mul_index C
    have hC_card : Nat.card C = Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) := by
      refine Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Subgroup.centralizer_le_pseudocentralizer _ _)).toEquiv
    rw [Subgroup.index_eq_card, hC_card,
      card_pseudocentralizer_singleton_of_not_mem_center hp hn hnc, mul_comm p] at hmul
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  have hcyc : IsCyclic (P ⧸ C) := isCyclic_of_prime_card hcard
  exact (zmodCyclicMulEquiv hcyc).symm.trans (by rw [hcard])

/-- **Lemma `pForm` (part 1)**: if `x ∈ P_ℓ(h)` and `h.x ≠ 0`, then there exists `a ∈ C(h)` such
that `x = (a|₁, a|₂, a|₃ + r₁⁻¹ * ℓ * p^{n - k₁ - 1})`. -/
theorem exists_centralizer_add_of_mem_pLayer_x {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h x : ModHeisenberg (p ^ n)} (hx : h.x ≠ 0) {l : ℕ} (hxP : x ∈ pLayer p n h l) :
    ∃ a ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))),
      x = mkVec a.x a.z (a.y + (zmodPartR h.x : ZMod (p ^ n))⁻¹ *
        (l : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - zmodPartK h.x - 1)) := by
  let shift : ZMod (p ^ n) := (zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
    (p : ZMod (p ^ n)) ^ (n - zmodPartK h.x - 1)
  have hmul : h.x * shift = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) :=
    zmod_mul_inv_shift hp hn hx l
  refine ⟨mkVec x.x x.z (x.y - shift), ?_, by ext <;> simp [shift]⟩
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
  change h.x * (x.y - shift) - h.y * x.x = 0
  have hxp := hxP
  rw [mem_pLayer_iff, paperComm_eq_mkVec] at hxp
  change h.x * x.y - h.y * x.x = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) at hxp
  linear_combination hxp - hmul

/-- **Lemma `pForm` (part 2)**: if `x ∈ P_ℓ(h)` and `h.y ≠ 0`, then there exists `a ∈ C(h)` such
that `x = (a|₁ - r₃⁻¹ * ℓ * p^{n - k₃ - 1}, a|₂, a|₃)`. -/
theorem exists_centralizer_sub_of_mem_pLayer_y {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h x : ModHeisenberg (p ^ n)} (hy : h.y ≠ 0) {l : ℕ} (hxP : x ∈ pLayer p n h l) :
    ∃ a ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))),
      x = mkVec (a.x - (zmodPartR h.y : ZMod (p ^ n))⁻¹ *
        (l : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - zmodPartK h.y - 1)) a.z a.y := by
  let shift : ZMod (p ^ n) := (zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
    (p : ZMod (p ^ n)) ^ (n - zmodPartK h.y - 1)
  have hmul : h.y * shift = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) :=
    zmod_mul_inv_shift hp hn hy l
  refine ⟨mkVec (x.x + shift) x.z x.y, ?_, by ext <;> simp [shift]⟩
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
  change h.x * x.y - h.y * (x.x + shift) = 0
  have hxp := hxP
  rw [mem_pLayer_iff, paperComm_eq_mkVec] at hxp
  change h.x * x.y - h.y * x.x = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) at hxp
  linear_combination hxp - hmul

/-- **P4 for `heisenbergProj`** (valid for ALL `n ≥ 1`, without needing `n ≥ 2`):
`|P(H)| = p³ * |C(q(H))|`. -/
theorem card_pseudocentralizer_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set _)) =
      p ^ 3 * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
        Set (ModHeisenberg (p ^ (n - 1))))) := by
  let E := GroupExtension.ofSurjective (heisenbergProj_surjective p n)
  have hP := E.natCard_pseudocentralizer H
  simpa only [E, GroupExtension.ofSurjective_rightHom, card_ker_heisenbergProj hp hn] using hP

/-- **Lemma `premain1`**: if `h ∉ Z(ℋ(p^n))` (`n ≥ 1`), then `|C(h)| = p² * |C(q(h))|`. -/
theorem card_centralizer_singleton_eq_sq_mul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) =
      p ^ 2 * Nat.card ↥(centralizer ({heisenbergProj p n h} : Set _)) := by
  have hP1 := card_pseudocentralizer_singleton_of_not_mem_center hp hn hnc
  have hP2 : Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set _)) =
      p ^ 3 * Nat.card ↥(centralizer ({heisenbergProj p n h} : Set _)) := by
    have hcl := Subgroup.pseudocentralizer_closure (heisenbergProj p n) ({h} : Set _)
    have hmap : ((zpowers h).map (heisenbergProj p n) : Set (ModHeisenberg (p ^ (n - 1)))) =
        (zpowers (heisenbergProj p n h) : Set (ModHeisenberg (p ^ (n - 1)))) := by
      ext x
      simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (map_zpow (heisenbergProj p n) h k).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨h ^ k, ⟨k, rfl⟩, map_zpow (heisenbergProj p n) h k⟩
    have hCeq : centralizer (zpowers (heisenbergProj p n h) : Set (ModHeisenberg (p ^ (n - 1)))) =
        centralizer ({heisenbergProj p n h} : Set _) := by
      rw [Subgroup.zpowers_eq_closure]
      exact Subgroup.centralizer_closure _
    rw [← Subgroup.zpowers_eq_closure h] at hcl
    rw [← hcl, card_pseudocentralizer_heisenbergProj hp hn (zpowers h), hmap, hCeq]
  have heq : p * Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) =
      p * (p ^ 2 * Nat.card ↥(centralizer ({heisenbergProj p n h} : Set _))) := by
    rw [← hP1, hP2]; ring
  exact Nat.eq_of_mul_eq_mul_left hp.pos heq

/-- **Section 5.1 Remark**: since `Z(ℋ(r))` is cyclic (`center_isCyclic`), any generating set `S`
of a subgroup `H ≤ ℋ(r)` may be replaced by a generating set `S'` with the same non-central
elements and at most one central element. -/
theorem exists_genSet_atMostOne_central {r : ℕ} {H : Subgroup (ModHeisenberg r)}
    {S : Set (ModHeisenberg r)} (hS : Subgroup.closure S = H) :
    ∃ S' : Set (ModHeisenberg r), Subgroup.closure S' = H ∧ nonCentral S' = nonCentral S ∧
      (S' ∩ (center (ModHeisenberg r) : Set (ModHeisenberg r))).Subsingleton ∧
      (S' ∩ (center (ModHeisenberg r) : Set (ModHeisenberg r))).ncard ≤ 1 := by
  let Z := center (ModHeisenberg r)
  by_cases hne : (S ∩ (Z : Set (ModHeisenberg r))).Nonempty
  · let K := Subgroup.closure (S ∩ (Z : Set (ModHeisenberg r)))
    have hKZ : K ≤ Z := (Subgroup.closure_le (K := Z)).mpr Set.inter_subset_right
    have : IsCyclic Z := center_isCyclic r
    obtain ⟨z, hz⟩ := (inferInstance : IsCyclic (K.subgroupOf Z)).exists_generator
    have hKz : K = Subgroup.zpowers (z : ModHeisenberg r) := by
      refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr z.2)
      obtain ⟨k, hk⟩ := hz ⟨⟨x, hKZ hx⟩, hx⟩
      exact ⟨k, congrArg (fun u : K.subgroupOf Z ↦ (u : ModHeisenberg r)) hk⟩
    have hsub : (insert (z : ModHeisenberg r) (nonCentral S) ∩
        (Z : Set (ModHeisenberg r))) = {(z : ModHeisenberg r)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, nonCentral,
        Set.mem_sdiff, SetLike.mem_coe]
      exact ⟨by rintro ⟨rfl | ⟨_, hnx⟩, hxZ⟩ <;> [rfl; exact False.elim (hnx hxZ)],
        by rintro rfl; exact ⟨Or.inl rfl, z.1.2⟩⟩
    refine ⟨insert (z : ModHeisenberg r) (nonCentral S), ?_, ?_, ?_, ?_⟩
    · rw [← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← hKz,
        ← Subgroup.closure_union]
      unfold nonCentral
      rw [Set.inter_union_sdiff, hS]
    · ext x
      have hzZ : (z : ModHeisenberg r) ∈ Z := z.1.2
      simp only [nonCentral, Set.mem_sdiff, Set.mem_insert_iff, SetLike.mem_coe]
      aesop
    · intro a ha b hb
      rw [hsub] at ha hb
      exact ha.trans hb.symm
    · rw [hsub, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨S, hS, rfl, by rw [hne]; exact Set.subsingleton_empty, by rw [hne]; simp⟩

/-- **Section 5.1 Remark (subgroup form)**: every subgroup `H ≤ ℋ(r)` admits a generating set
containing at most one central element. -/
theorem exists_subgroup_genSet_atMostOne_central {r : ℕ} (H : Subgroup (ModHeisenberg r)) :
    ∃ S : Set (ModHeisenberg r), Subgroup.closure S = H ∧
      (S ∩ (center (ModHeisenberg r) : Set (ModHeisenberg r))).Subsingleton ∧
      (S ∩ (center (ModHeisenberg r) : Set (ModHeisenberg r))).ncard ≤ 1 :=
  let ⟨S', hS', _, hsub, hcard⟩ :=
    exists_genSet_atMostOne_central (H := H) (Subgroup.closure_eq H)
  ⟨S', hS', hsub, hcard⟩

/-- **Corollary `premain2` (1)**: if `(H ⊔ Z)/Z` is nontrivial and cyclic (for `n ≥ 1`), then
`|C(H)| = p² * |C(q(H))|`. -/
theorem card_centralizer_eq_sq_mul_of_isCyclic_sup_center {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n)))
    (hne : ¬ H ≤ center (ModHeisenberg (p ^ n)))
    (hcyc : IsCyclic (H ⧸ (center (ModHeisenberg (p ^ n))).subgroupOf H)) :
    Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) =
      p ^ 2 * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
        Set (ModHeisenberg (p ^ (n - 1))))) := by
  let Z := center (ModHeisenberg (p ^ n))
  let ZH := Z.subgroupOf H
  obtain ⟨g₀, hgen⟩ := hcyc.exists_generator
  obtain ⟨⟨h₁, hh₁⟩, rfl⟩ := QuotientGroup.mk_surjective g₀
  have h₁_nc : h₁ ∉ Z := by
    intro hc
    have htriv : (QuotientGroup.mk (s := ZH) ⟨h₁, hh₁⟩ : H ⧸ ZH) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hc
    obtain ⟨h, hh, hnc⟩ := IsConcreteLE.not_le_iff_exists.mp hne
    obtain ⟨k, hk⟩ := hgen (QuotientGroup.mk (s := ZH) ⟨h, hh⟩)
    change (QuotientGroup.mk (s := ZH) ⟨h₁, hh₁⟩ : H ⧸ ZH) ^ k =
      QuotientGroup.mk (s := ZH) ⟨h, hh⟩ at hk
    rw [htriv, one_zpow] at hk
    exact hnc ((QuotientGroup.eq_one_iff (⟨h, hh⟩ : H)).mp hk.symm)
  have hdecomp : ∀ x ∈ H, ∃ k : ℤ, ∃ z ∈ Z, x = h₁ ^ k * z := by
    intro x hx
    obtain ⟨k, hk⟩ := hgen (QuotientGroup.mk (s := ZH) ⟨x, hx⟩)
    have hpow : (QuotientGroup.mk (s := ZH) ⟨h₁ ^ k, H.zpow_mem hh₁ k⟩ : H ⧸ ZH) =
        QuotientGroup.mk (s := ZH) ⟨x, hx⟩ := by
      change (QuotientGroup.mk (s := ZH) ⟨h₁, hh₁⟩ : H ⧸ ZH) ^ k =
        QuotientGroup.mk (s := ZH) ⟨x, hx⟩ at hk
      rw [← QuotientGroup.mk_zpow] at hk
      exact hk
    have hdiff : (⟨h₁ ^ k, H.zpow_mem hh₁ k⟩ : H)⁻¹ * ⟨x, hx⟩ ∈ ZH :=
      QuotientGroup.eq.mp hpow
    have hmemZ : (h₁ ^ k)⁻¹ * x ∈ Z := hdiff
    refine ⟨k, (h₁ ^ k)⁻¹ * x, hmemZ, by group⟩
  have hCH_eq : centralizer (H : Set (ModHeisenberg (p ^ n))) =
      centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) := by
    refine le_antisymm (centralizer_le (Set.singleton_subset_iff.mpr hh₁)) ?_
    intro g hg x hx
    obtain ⟨k, z, hz, rfl⟩ := hdecomp x hx
    have hgu : h₁ ^ k * g = g * h₁ ^ k :=
      Commute.zpow_left (hg h₁ (Set.mem_singleton h₁)) k
    have hgz : z * g = g * z := ((Subgroup.mem_center_iff.mp hz) g).symm
    calc (h₁ ^ k * z) * g = h₁ ^ k * (z * g) := mul_assoc _ _ _
      _ = h₁ ^ k * (g * z) := by rw [hgz]
      _ = (h₁ ^ k * g) * z := (mul_assoc _ _ _).symm
      _ = (g * h₁ ^ k) * z := by rw [hgu]
      _ = g * (h₁ ^ k * z) := mul_assoc _ _ _
  have hqCH_eq : centralizer (H.map (heisenbergProj p n) : Set (ModHeisenberg (p ^ (n - 1)))) =
      centralizer ({heisenbergProj p n h₁} : Set _) := by
    refine le_antisymm (centralizer_le (Set.singleton_subset_iff.mpr
      (Subgroup.mem_map_of_mem _ hh₁))) ?_
    rintro g hg y ⟨x, hx, rfl⟩
    obtain ⟨k, z, hz, rfl⟩ := hdecomp x hx
    have hgu : heisenbergProj p n (h₁ ^ k) * g = g * heisenbergProj p n (h₁ ^ k) := by
      rw [map_zpow]
      exact Commute.zpow_left (hg (heisenbergProj p n h₁) (Set.mem_singleton _)) k
    have hgz : heisenbergProj p n z * g = g * heisenbergProj p n z := by
      obtain ⟨w, rfl⟩ := heisenbergProj_surjective p n g
      rw [← map_mul, ← map_mul, ((Subgroup.mem_center_iff.mp hz) w).symm]
    rw [map_mul, mul_assoc, hgz, ← mul_assoc, hgu, mul_assoc]
  rw [hCH_eq, hqCH_eq]
  exact card_centralizer_singleton_eq_sq_mul hp hn h₁_nc

/-- **Corollary `premain2` (2)**: if `H ≤ Z(ℋ(p^n))` (`n ≥ 1`), then
`|C(H)| = p³ * |C(q(H))|`. -/
theorem card_centralizer_eq_cube_mul_of_le_center {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} (hZ : H ≤ center (ModHeisenberg (p ^ n))) :
    Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) =
      p ^ 3 * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
        Set (ModHeisenberg (p ^ (n - 1))))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.pos (n - 1)).ne'⟩
  have hC1 : centralizer (H : Set (ModHeisenberg (p ^ n))) = ⊤ :=
    centralizer_eq_top_iff_subset.mpr hZ
  have hmapZ : H.map (heisenbergProj p n) ≤ center (ModHeisenberg (p ^ (n - 1))) := by
    rintro y ⟨x, hx, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨w, rfl⟩ := heisenbergProj_surjective p n z
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp (hZ hx)) w]
  have hC2 : centralizer (H.map (heisenbergProj p n) : Set (ModHeisenberg (p ^ (n - 1)))) = ⊤ :=
    centralizer_eq_top_iff_subset.mpr hmapZ
  rw [hC1, hC2, Subgroup.card_top, Subgroup.card_top, card_modHeisenberg, card_modHeisenberg]
  calc (p ^ n) ^ 3 = (p * p ^ (n - 1)) ^ 3 := by rw [← pow_succ', Nat.sub_add_cancel hn]
    _ = p ^ 3 * (p ^ (n - 1)) ^ 3 := by ring

/-- Helper homomorphism from `P(H)` to `Multiplicative (ZMod p)` induced by a non-central
element `h ∈ H†`. -/
private noncomputable def factorHom {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n)))
    (h : nonCentral (H : Set (ModHeisenberg (p ^ n)))) :
    ↥(Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))) →*
      Multiplicative (ZMod p) :=
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
  let Ph := Subgroup.pseudocentralizer (heisenbergProj p n) ({h.1} : Set (ModHeisenberg (p ^ n)))
  let Ch := (centralizer ({h.1} : Set (ModHeisenberg (p ^ n)))).subgroupOf Ph
  have : Ch.Normal := normal_centralizer_in_pseudocentralizer _
  have hP_le : P ≤ Ph :=
    Subgroup.pseudocentralizer_antitone _ (Set.singleton_subset_iff.mpr h.2.1)
  (pseudocentralizerQuotientCentralizerMulEquiv hp hn h.2.2).toMonoidHom.comp
    ((QuotientGroup.mk' Ch).comp (Subgroup.inclusion hP_le))

private lemma factorHom_eq_one_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n)))
    (h : nonCentral (H : Set (ModHeisenberg (p ^ n))))
    (x : Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))) :
    factorHom hp hn H h x = 1 ↔ x.1 ∈ centralizer ({h.1} : Set (ModHeisenberg (p ^ n))) := by
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
  let Ph := Subgroup.pseudocentralizer (heisenbergProj p n) ({h.1} : Set (ModHeisenberg (p ^ n)))
  let Ch := (centralizer ({h.1} : Set (ModHeisenberg (p ^ n)))).subgroupOf Ph
  have : Ch.Normal := normal_centralizer_in_pseudocentralizer _
  have hP_le : P ≤ Ph :=
    Subgroup.pseudocentralizer_antitone _ (Set.singleton_subset_iff.mpr h.2.1)
  change (pseudocentralizerQuotientCentralizerMulEquiv hp hn h.2.2)
      (QuotientGroup.mk' Ch ⟨x.1, hP_le x.2⟩) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rfl

/-- **Lemma `diagramChasing` (structural embedding & rank bound ≤ 2)**:
for any `H ≤ ℋ(p^n)` (`n ≥ 1`), `P(H) / C(H)` is a finite elementary abelian `p`-group
generated by at most `2` elements, hence isomorphic to `1`, `ZMod p`, or `ZMod p × ZMod p`;
moreover if `P(H) ≠ C(H)`, then `P(H) / C(H) ≃* Multiplicative (ZMod p)` or
`Multiplicative (ZMod p × ZMod p)`. (In `InjectiveSets.lean`, Theorem `main` establishes
`P(H) = C(H) ↔ H ≤ Z(ℋ(p^n))`.) -/
theorem pseudocentralizer_quotient_centralizer_le_two_gen {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    (∀ a b : P ⧸ C, a * b = b * a) ∧ (∀ a : P ⧸ C, a ^ p = 1) ∧
      (Nat.card (P ⧸ C) = 1 ∨ Nat.card (P ⧸ C) = p ∨ Nat.card (P ⧸ C) = p ^ 2) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
  let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
  have : C.Normal := normal_centralizer_in_pseudocentralizer _
  let D : Type := nonCentral (H : Set (ModHeisenberg (p ^ n))) → Multiplicative (ZMod p)
  let θ_raw : P →* D :=
    { toFun := fun x h ↦ factorHom hp hn H h x
      map_one' := funext fun h ↦ map_one (factorHom hp hn H h)
      map_mul' := fun x y ↦ funext fun h ↦ map_mul (factorHom hp hn H h) x y }
  have hker_eq : θ_raw.ker = C := by
    ext x
    rw [MonoidHom.mem_ker]
    change (fun h ↦ factorHom hp hn H h x) = 1 ↔ x.1 ∈ centralizer (H : Set (ModHeisenberg (p ^ n)))
    rw [funext_iff]
    simp only [Pi.one_apply, factorHom_eq_one_iff]
    have hcl : centralizer (H : Set (ModHeisenberg (p ^ n))) =
        centralizer (nonCentral (H : Set (ModHeisenberg (p ^ n)))) := by
      simpa only [Subgroup.closure_eq] using
        centralizer_closure_eq_nonCentral (H : Set (ModHeisenberg (p ^ n)))
    rw [hcl]
    constructor
    · intro h a ha
      exact h ⟨a, ha⟩ a rfl
    · intro h a b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact h a.1 a.2
  let θ : (P ⧸ C) →* D := QuotientGroup.lift C θ_raw hker_eq.symm.le
  have hθ_inj : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, hker_eq]
    exact eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hq
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hx)
  have hcomm : ∀ a b : P ⧸ C, a * b = b * a := fun a b ↦ by
    apply hθ_inj
    rw [map_mul, map_mul, mul_comm]
  have hexp : ∀ a : P ⧸ C, a ^ p = 1 := fun a ↦ by
    apply hθ_inj
    rw [map_pow, map_one]
    funext h
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (θ a h)) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  refine ⟨hcomm, hexp, ?_⟩
  let projXY_P : P →* Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) :=
    HeisenbergGroup.projXY.comp P.subtype
  let R := projXY_P.range
  let fstHom : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ n)) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n)))
  let sndHom : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ n)) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n)))
  have hcyc1 : IsCyclic (R.map fstHom) := Subgroup.isCyclic _
  have hkerR_cyc : IsCyclic (fstHom.domRestrict R).ker := by
    have hinj : Function.Injective
        ((sndHom.comp R.subtype).comp (fstHom.domRestrict R).ker.subtype) := by
      intro ⟨⟨a, haR⟩, haK⟩ ⟨⟨b, hbR⟩, hbK⟩ heq
      have hfst_a : (Multiplicative.toAdd a).1 = 0 :=
        congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp haK)
      have hfst_b : (Multiplicative.toAdd b).1 = 0 :=
        congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hbK)
      have hsnd : (Multiplicative.toAdd a).2 = (Multiplicative.toAdd b).2 :=
        congrArg Multiplicative.toAdd heq
      exact Subtype.ext (Subtype.ext (Multiplicative.toAdd.injective (Prod.ext
        (hfst_a.trans hfst_b.symm) hsnd)))
    exact isCyclic_of_injective _ hinj
  obtain ⟨⟨u₁_val, hx₁⟩, hu₁_gen⟩ := hcyc1.exists_generator
  obtain ⟨r₁, hr₁R, hr₁_fst⟩ := (Subgroup.mem_map).mp hx₁
  obtain ⟨y₁, hy₁⟩ := hr₁R
  obtain ⟨⟨r₂, hr₂K⟩, hr₂_gen⟩ := hkerR_cyc.exists_generator
  obtain ⟨y₂, hy₂⟩ := r₂.2
  let q₁ : P ⧸ C := QuotientGroup.mk y₁
  let q₂ : P ⧸ C := QuotientGroup.mk y₂
  have hgen2 : ∀ q : P ⧸ C, ∃ k₁ k₂ : ℕ, k₁ < p ∧ k₂ < p ∧ q = q₁ ^ k₁ * q₂ ^ k₂ := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m₁, hm₁⟩ := hu₁_gen ⟨fstHom (projXY_P y), Subgroup.mem_map_of_mem _ ⟨y, rfl⟩⟩
    have hm₁' : fstHom (projXY_P y₁) ^ m₁ = fstHom (projXY_P y) := by
      have h := congrArg (Subtype.val : ↥(R.map fstHom) → _) hm₁
      change u₁_val ^ m₁ = fstHom (projXY_P y) at h
      rwa [← hr₁_fst, ← hy₁] at h
    let d : R := ⟨projXY_P (y₁ ^ (-m₁) * y), ⟨_, rfl⟩⟩
    have hdK : d ∈ (fstHom.domRestrict R).ker := by
      rw [MonoidHom.mem_ker]
      change fstHom (projXY_P (y₁ ^ (-m₁) * y)) = 1
      rw [map_mul, map_mul, map_zpow, map_zpow, zpow_neg, hm₁', inv_mul_cancel]
    obtain ⟨m₂, hm₂⟩ := hr₂_gen ⟨d, hdK⟩
    have hm₂' : projXY_P y₂ ^ m₂ = projXY_P (y₁ ^ (-m₁) * y) := by
      have h := congrArg (fun u : (fstHom.domRestrict R).ker ↦ u.1.1) hm₂
      change (r₂ : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) ^ m₂ =
        projXY_P (y₁ ^ (-m₁) * y) at h
      rwa [← hy₂] at h
    have hy_ker : (y₂ ^ (-m₂) * (y₁ ^ (-m₁) * y)) ∈ projXY_P.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, zpow_neg, hm₂', inv_mul_cancel]
    have hker_le_C' : projXY_P.ker ≤ C := by
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      change HeisenbergGroup.projXY x.1 = 1 at hx
      rw [HeisenbergGroup.projXY_apply] at hx
      have hxy : x.1.x = 0 ∧ x.1.y = 0 := Prod.ext_iff.mp (Multiplicative.ofAdd.injective hx)
      have hz : x.1 ∈ center (ModHeisenberg (p ^ n)) := mem_center_iff.mpr hxy
      change x.1 ∈ centralizer (H : Set (ModHeisenberg (p ^ n)))
      intro a _
      exact (Subgroup.mem_center_iff.mp hz) a
    have hCmem : y₂ ^ (-m₂) * (y₁ ^ (-m₁) * y) ∈ C := hker_le_C' hy_ker
    have hq_eq : (QuotientGroup.mk y : P ⧸ C) = q₁ ^ m₁ * q₂ ^ m₂ := by
      have h1 : (QuotientGroup.mk (y₂ ^ (-m₂) * (y₁ ^ (-m₁) * y)) : P ⧸ C) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hCmem
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow] at h1
      change q₂ ^ (-m₂) * (q₁ ^ (-m₁) * QuotientGroup.mk y) = 1 at h1
      have h2 := eq_inv_of_mul_eq_one_right h1
      rw [zpow_neg (q₂) m₂] at h2
      have h3 : q₁ ^ m₁ * (q₁ ^ (-m₁) * QuotientGroup.mk y) = q₁ ^ m₁ * q₂ ^ m₂ := by
        rw [h2, inv_inv]
      simpa only [← mul_assoc, zpow_neg, mul_inv_cancel, one_mul] using h3
    have hpow_mod : ∀ (u : P ⧸ C) (m : ℤ), ∃ k : ℕ, k < p ∧ u ^ m = u ^ k := by
      intro u m
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hm_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hp_pos
      have hm_nn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m hp_pos.ne'
      refine ⟨(m % (p : ℤ)).toNat, ?_, ?_⟩
      · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hm_nn]; exact hm_lt)
      · have hdiv := Int.mul_ediv_add_emod m (p : ℤ)
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul]
        have hup : u ^ (p : ℤ) = 1 := by simpa using hexp u
        rw [hup, one_zpow, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hm_nn]
    obtain ⟨k₁, hk₁, hq₁⟩ := hpow_mod q₁ m₁
    obtain ⟨k₂, hk₂, hq₂⟩ := hpow_mod q₂ m₂
    exact ⟨k₁, k₂, hk₁, hk₂, by rw [hq_eq, hq₁, hq₂]⟩
  have hcard_le : Nat.card (P ⧸ C) ≤ p ^ 2 := by
    let f : Fin p × Fin p → P ⧸ C := fun ij ↦ q₁ ^ ij.1.val * q₂ ^ ij.2.val
    have hf : Function.Surjective f := fun q ↦ by
      obtain ⟨k₁, k₂, hk₁, hk₂, hq⟩ := hgen2 q
      exact ⟨(⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩), hq.symm⟩
    calc Nat.card (P ⧸ C)
        ≤ Nat.card (Fin p × Fin p) := Nat.card_le_card_of_surjective f hf
      _ = p ^ 2 := by simp [sq]
  have hisp : IsPGroup p (P ⧸ C) := fun q ↦ ⟨1, by simpa using hexp q⟩
  obtain ⟨m, hm⟩ := hisp.exists_card_eq
  rw [hm] at hcard_le ⊢
  have hm_le : m ≤ 2 := by
    by_contra hm_gt
    have h3 : 3 ≤ m := by omega
    have hp3 : p ^ 3 ≤ p ^ m := Nat.pow_le_pow_right hp.pos h3
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  interval_cases m
  · left; simp
  · right; left; simp
  · right; right; rfl

end Section5Part1

end Papers.arxiv_2405_07080

