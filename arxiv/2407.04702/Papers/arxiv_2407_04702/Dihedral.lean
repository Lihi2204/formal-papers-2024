module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v2), https://arxiv.org/abs/2407.04702v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04702.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral Symmetries and the Potential Quadratic Form $H_\theta$

Dihedral group $D_n$ action $(P, S)$ on mass vectors and $(\mathcal{P}, \mathcal{S})$ on
$\mathcal{K}_0$, invariance of `powerLawPotential` and `IsCenteredCocircularCC`, and the
symmetric inverse-distance matrix $H_\theta$ with its quadratic-form identity for
`arXiv:2407.04702v2`.

## Main declarations

- `Papers.arxiv_2407_04702.dihedralP`, `Papers.arxiv_2407_04702.dihedralS`,
  `Papers.arxiv_2407_04702.dihedralPerm`, `Papers.arxiv_2407_04702.dihedralMass`: dihedral
  generators $P, S$, group homomorphism $D_n \to \mathrm{Perm}(\mathrm{Fin}\, n)$, and action
  $g \cdot m$ on mass vectors.
- `Papers.arxiv_2407_04702.angleActP`, `Papers.arxiv_2407_04702.angleActS`,
  `Papers.arxiv_2407_04702.dihedralAngle`, `Papers.arxiv_2407_04702.angleGap`: dihedral action
  $\hat{g} \theta$ on $\mathcal{K}_0$, group-action laws, geometric equivariance of `circlePos`,
  and invariance of `powerLawPotential` and `IsCenteredCocircularCC`.
- `Papers.arxiv_2407_04702.potentialMatrix`, `Papers.arxiv_2407_04702.potentialQuadForm`,
  `Papers.arxiv_2407_04702.potentialQuadForm_sub_eq_two_mul_potential_sub`: symmetric matrix
  $H_\theta$ and identity $(y - m)^T H_\theta (y - m) = 2(U_\alpha(y, \theta) - U_\alpha(m,
  \theta))$.

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v2`):
- Section `\label{sec:basic}` (L161–220): matrix group $D_n$ action $(P, S, \mathcal{P},
  \mathcal{S})$ and quadratic form $H_{\mathbf{m}}(x)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### Dihedral group $D_n$ actions on masses and $\mathcal{K}_0$ -/

section DihedralAction

/-- Generator $P$ as the cyclic shift $i \mapsto i + 1$ on `Fin n`. -/
def dihedralP (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

lemma dihedralP_def (n : ℕ) [NeZero n] : dihedralP n = Equiv.addRight (1 : Fin n) := by rfl

@[simp, grind =]
lemma dihedralP_apply {n : ℕ} [NeZero n] (i : Fin n) : dihedralP n i = i + 1 := by rfl

/-- Generator $S$ as the permutation fixing the last body $n - 1$ and reflecting
$i \mapsto n - 2 - i$ for $i < n - 1$ (corresponding to $n \mapsto n$, $i \mapsto n - i$ in
1-based indexing). -/
def dihedralS (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := if i.val + 1 = n then i else ⟨n - 2 - i.val, by have := i.isLt; omega⟩
  invFun i := if i.val + 1 = n then i else ⟨n - 2 - i.val, by have := i.isLt; omega⟩
  left_inv i := by
    have hilt := i.isLt
    by_cases h : i.val + 1 = n
    · simp [h]
    · have hj : (n - 2 - i.val) + 1 ≠ n := by omega
      simp only [h, hj, ↓reduceIte]
      apply Fin.ext; dsimp; omega
  right_inv i := by
    have hilt := i.isLt
    by_cases h : i.val + 1 = n
    · simp [h]
    · have hj : (n - 2 - i.val) + 1 ≠ n := by omega
      simp only [h, hj, ↓reduceIte]
      apply Fin.ext; dsimp; omega

lemma dihedralS_apply_last {n : ℕ} (hn : 0 < n) :
    dihedralS n hn ⟨n - 1, Nat.sub_lt hn one_pos⟩ = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by
  have h : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  change (if (n - 1) + 1 = n then _ else _) = _
  simp [h]

lemma dihedralS_apply_lt {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i.val + 1 < n) :
    dihedralS n hn i = ⟨n - 2 - i.val, by have := i.isLt; omega⟩ := by
  change (if i.val + 1 = n then _ else _) = _
  simp [hi.ne]

@[simp]
lemma dihedralS_sq {n : ℕ} (hn : 0 < n) (i : Fin n) : dihedralS n hn (dihedralS n hn i) = i :=
  (dihedralS n hn).left_inv i

private def shift1ZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := ((i.val + 1 : ℕ) : ZMod n)
  invFun x := ⟨(x.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  left_inv i := by
    have hn : 0 < n := NeZero.pos n
    have hilt := i.isLt
    apply Fin.ext
    change (((((i.val + 1 : ℕ) : ZMod n).val + n - 1) % n)) = i.val
    rw [ZMod.val_natCast]
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
    · have hi : i.val + 1 = n := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn one_pos)]
      omega
  right_inv x := by
    have hn : 0 < n := NeZero.pos n
    have hlt : x.val < n := ZMod.val_lt x
    change ((((x.val + n - 1) % n + 1 : ℕ) : ZMod n)) = x
    have hmod : (x.val + n - 1) % n + 1 = if x.val = 0 then n else x.val := by
      split_ifs with hx
      · rw [hx, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn one_pos)]; omega
      · rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]
    rw [hmod]
    split_ifs with hx
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero x).mp hx).symm
    · exact ZMod.natCast_zmod_val x

private lemma shift1ZModEquiv_add (n : ℕ) [NeZero n] (i j : Fin n) :
    shift1ZModEquiv n (i + j) = shift1ZModEquiv n i + (j.val : ZMod n) := by
  dsimp [shift1ZModEquiv]
  rw [Fin.val_add]
  push_cast
  rw [ZMod.natCast_mod]
  push_cast
  ring

private lemma shift1ZModEquiv_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    shift1ZModEquiv n (i + 1) = shift1ZModEquiv n i + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; exact Subsingleton.elim _ _
  · have h1lt : 1 < n := by omega
    rw [shift1ZModEquiv_add]
    have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1lt
    rw [h1val, Nat.cast_one]

private lemma shift1ZModEquiv_dihedralS {n : ℕ} [NeZero n] (i : Fin n) :
    shift1ZModEquiv n (dihedralS n (NeZero.pos n) i) = -shift1ZModEquiv n i := by
  dsimp [shift1ZModEquiv]
  have hilt := i.isLt
  by_cases h : i.val + 1 = n
  · have hieq : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hieq, dihedralS_apply_last (NeZero.pos n)]
    have hs : ((n - 1 : ℕ) + 1 : ℕ) = n := Nat.sub_add_cancel (NeZero.pos n)
    change (((n - 1 + 1 : ℕ) : ZMod n)) = -(((n - 1 + 1 : ℕ) : ZMod n))
    rw [hs, ZMod.natCast_self, neg_zero]
  · have hi : i.val + 1 < n := by omega
    rw [dihedralS_apply_lt (NeZero.pos n) hi]
    change (((n - 2 - i.val + 1 : ℕ) : ZMod n)) = -((i.val + 1 : ℕ) : ZMod n)
    rw [eq_neg_iff_add_eq_zero]
    have hsum : (n - 2 - i.val + 1) + (i.val + 1) = n := by omega
    have h1 : (((n - 2 - i.val + 1) + (i.val + 1) : ℕ) : ZMod n) = 0 := by
      rw [hsum, ZMod.natCast_self]
    rwa [Nat.cast_add] at h1

private def dihedralZModPerm (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | DihedralGroup.r a => Equiv.addRight (-a)
    | DihedralGroup.sr a => Equiv.subLeft a
  map_one' := by
    change Equiv.addRight (-(0 : ZMod n)) = 1
    apply Equiv.ext; intro x; simp
  map_mul' g h := by
    rcases g with a | a <;> rcases h with b | b <;> apply Equiv.ext <;> intro x <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> ring

/-- Permutation representation $D_n \to \mathrm{Perm}(\mathrm{Fin}\, n)$ sending
$g \mapsto \sigma_g$ so that $(g \cdot m)_i = m(\sigma_{g^{-1}}(i))$. -/
def dihedralPerm (n : ℕ) [NeZero n] : DihedralGroup n →* Equiv.Perm (Fin n) where
  toFun g := Equiv.permCongr (shift1ZModEquiv n).symm (dihedralZModPerm n g)
  map_one' := by
    ext i
    simp [Equiv.permCongr_apply]
  map_mul' g h := by
    ext i
    simp [Equiv.permCongr_apply, map_mul]

lemma dihedralPerm_r_apply {n : ℕ} [NeZero n] (a : ZMod n) (i : Fin n) :
    dihedralPerm n (DihedralGroup.r a) i = i + ⟨(-a).val, ZMod.val_lt (-a)⟩ := by
  apply (shift1ZModEquiv n).injective
  rw [shift1ZModEquiv_add]
  dsimp only [dihedralPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.coe_fn_mk, Equiv.symm_symm]
  rw [(shift1ZModEquiv n).apply_symm_apply, ZMod.natCast_zmod_val]
  rfl

lemma dihedralPerm_r_inv_apply {n : ℕ} [NeZero n] (a : ZMod n) (i : Fin n) :
    dihedralPerm n (DihedralGroup.r a)⁻¹ i = i + ⟨a.val, ZMod.val_lt a⟩ := by
  have hinv : (DihedralGroup.r a)⁻¹ = DihedralGroup.r (-a) := rfl
  rw [hinv, dihedralPerm_r_apply, neg_neg]

lemma dihedralPerm_r_one_inv {n : ℕ} [NeZero n] :
    dihedralPerm n (DihedralGroup.r 1)⁻¹ = dihedralP n := by
  apply Equiv.ext; intro i
  apply (shift1ZModEquiv n).injective
  rw [dihedralPerm_r_inv_apply, dihedralP_apply, shift1ZModEquiv_add, shift1ZModEquiv_add_one,
    ZMod.natCast_zmod_val]

lemma dihedralPerm_sr_apply {n : ℕ} [NeZero n] (b : ZMod n) (i : Fin n) :
    dihedralPerm n (DihedralGroup.sr b) i =
      dihedralS n (NeZero.pos n) i + ⟨b.val, ZMod.val_lt b⟩ := by
  apply (shift1ZModEquiv n).injective
  rw [shift1ZModEquiv_add, shift1ZModEquiv_dihedralS, ZMod.natCast_zmod_val]
  dsimp only [dihedralPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.coe_fn_mk, Equiv.symm_symm]
  rw [(shift1ZModEquiv n).apply_symm_apply]
  change b - shift1ZModEquiv n i = -shift1ZModEquiv n i + b
  ring

lemma dihedralPerm_sr_inv_apply {n : ℕ} [NeZero n] (b : ZMod n) (i : Fin n) :
    dihedralPerm n (DihedralGroup.sr b)⁻¹ i =
      dihedralS n (NeZero.pos n) i + ⟨b.val, ZMod.val_lt b⟩ := by
  have hinv : (DihedralGroup.sr b)⁻¹ = DihedralGroup.sr b := rfl
  rw [hinv, dihedralPerm_sr_apply]

lemma dihedralPerm_sr_zero_inv {n : ℕ} [NeZero n] :
    dihedralPerm n (DihedralGroup.sr 0)⁻¹ = dihedralS n (NeZero.pos n) := by
  apply Equiv.ext; intro i
  rw [dihedralPerm_sr_inv_apply]
  have hzero : (⟨(0 : ZMod n).val, ZMod.val_lt 0⟩ : Fin n) = 0 :=
    Fin.ext (by simp [ZMod.val_zero])
  rw [hzero, add_zero]

/-- Left dihedral action $g \cdot m$ on mass vectors `Fin n → ℝ`. -/
def dihedralMass {n : ℕ} [NeZero n] (g : DihedralGroup n) (m : Fin n → ℝ) : Fin n → ℝ :=
  m ∘ ⇑(dihedralPerm n g⁻¹)

lemma dihedralMass_def {n : ℕ} [NeZero n] (g : DihedralGroup n) (m : Fin n → ℝ) :
    dihedralMass g m = m ∘ ⇑(dihedralPerm n g⁻¹) := by rfl

@[simp, grind =]
lemma dihedralMass_one {n : ℕ} [NeZero n] (m : Fin n → ℝ) :
    dihedralMass (1 : DihedralGroup n) m = m := by
  simp [dihedralMass_def]

@[simp, grind =]
lemma dihedralMass_mul {n : ℕ} [NeZero n] (g h : DihedralGroup n) (m : Fin n → ℝ) :
    dihedralMass (g * h) m = dihedralMass g (dihedralMass h m) := by
  ext i
  simp [dihedralMass_def, mul_inv_rev, map_mul]

@[simp, grind =]
lemma dihedralMass_r_apply {n : ℕ} [NeZero n] (a : ZMod n) (m : Fin n → ℝ) (i : Fin n) :
    dihedralMass (DihedralGroup.r a) m i = m (i + ⟨a.val, ZMod.val_lt a⟩) := by
  rw [dihedralMass_def, Function.comp_apply, dihedralPerm_r_inv_apply]

@[simp, grind =]
lemma dihedralMass_sr_apply {n : ℕ} [NeZero n] (b : ZMod n) (m : Fin n → ℝ) (i : Fin n) :
    dihedralMass (DihedralGroup.sr b) m i =
      m (dihedralS n (NeZero.pos n) i + ⟨b.val, ZMod.val_lt b⟩) := by
  rw [dihedralMass_def, Function.comp_apply, dihedralPerm_sr_inv_apply]

lemma dihedralMass_r_one {n : ℕ} [NeZero n] (m : Fin n → ℝ) (i : Fin n) :
    dihedralMass (DihedralGroup.r 1) m i = m (i + 1) := by
  rw [dihedralMass_def, Function.comp_apply, dihedralPerm_r_one_inv, dihedralP_apply]

lemma dihedralMass_sr_zero {n : ℕ} [NeZero n] (m : Fin n → ℝ) (i : Fin n) :
    dihedralMass (DihedralGroup.sr 0) m i = m (dihedralS n (NeZero.pos n) i) := by
  rw [dihedralMass_def, Function.comp_apply, dihedralPerm_sr_zero_inv]

lemma sum_dihedralMass {n : ℕ} [NeZero n] (g : DihedralGroup n) (m : Fin n → ℝ) :
    ∑ i, dihedralMass g m i = ∑ i, m i := by
  simpa [dihedralMass_def, Function.comp_apply] using
    Equiv.sum_comp (dihedralPerm n g⁻¹) m

/-- Action of $\mathcal{P}$ on angle vectors $\theta : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def angleActP {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val + 1 < n then θ ⟨i.val + 1, h⟩ - θ ⟨0, hn⟩ else 2 * π

lemma angleActP_def {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    angleActP hn θ =
      fun i ↦ if h : i.val + 1 < n then θ ⟨i.val + 1, h⟩ - θ ⟨0, hn⟩ else 2 * π := by
  rfl

/-- Action of $\mathcal{S}$ on angle vectors $\theta : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def angleActS {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then 2 * π else 2 * π - θ ⟨n - 2 - i.val, by have := i.isLt; omega⟩

lemma angleActS_def {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    angleActS hn θ =
      fun i ↦ if i.val + 1 = n then 2 * π
        else 2 * π - θ ⟨n - 2 - i.val, by have := i.isLt; omega⟩ := by
  rfl

/-- Consecutive angular gaps on the circle for $\theta \in \mathcal{K}_0$ (wrapping at $2\pi$). -/
noncomputable def angleGap {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then θ ⟨i.val + 1, h⟩ - θ i
  else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩

lemma angleGap_def {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    angleGap θ i =
      if h : i.val + 1 < n then θ ⟨i.val + 1, h⟩ - θ i
      else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩ := by
  rfl

lemma angleGap_inj {n : ℕ} {θ₁ θ₂ : Fin n → ℝ} (hθ₁ : IsCircleAngleOrder θ₁)
    (_hθ₂ : IsCircleAngleOrder θ₂) (hgap : ∀ i, angleGap θ₁ i = angleGap θ₂ i) :
    θ₁ = θ₂ := by
  have hn := hθ₁.n_pos
  have h0 : θ₁ ⟨0, hn⟩ = θ₂ ⟨0, hn⟩ := by
    have hlast := hgap ⟨n - 1, Nat.sub_lt hn one_pos⟩
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simpa [angleGap, hnot] using hlast
  have hrec : ∀ k (hk : k < n), θ₁ ⟨k, hk⟩ = θ₂ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      have hgk := hgap ⟨k, hk_lt⟩
      simp only [angleGap, hk, ↓reduceDIte] at hgk
      have ihk := ih hk_lt
      linarith
  funext i
  exact hrec i.val i.isLt

lemma angleActP_isCircleAngleOrder {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    IsCircleAngleOrder (angleActP hθ.n_pos θ) := by
  have hn := hθ.n_pos
  rw [isCircleAngleOrder_iff]
  refine ⟨hn, ?_, ?_, ?_⟩
  · dsimp [angleActP]
    split_ifs with h1
    · exact sub_pos.mpr (hθ.strictMono (show (⟨0, hn⟩ : Fin n) < ⟨1, h1⟩ from Nat.zero_lt_one))
    · exact Real.two_pi_pos
  · intro a b hab
    by_cases hb : b.val + 1 < n
    · have ha : a.val + 1 < n := by omega
      dsimp only [angleActP]; simp only [ha, hb, ↓reduceDIte]
      have hlt : (⟨a.val + 1, ha⟩ : Fin n) < ⟨b.val + 1, hb⟩ :=
        Nat.add_lt_add_right (show a.val < b.val from hab) 1
      exact sub_lt_sub_right (hθ.strictMono hlt) _
    · have hblt := b.isLt
      have habv : a.val < b.val := hab
      have ha : a.val + 1 < n := by omega
      dsimp only [angleActP]; simp only [ha, hb, ↓reduceDIte]
      have hle := hθ.le_two_pi ⟨a.val + 1, ha⟩
      linarith [hθ.zero_pos]
  · dsimp [angleActP]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp [hnot]

lemma angleActS_isCircleAngleOrder {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    IsCircleAngleOrder (angleActS hθ.n_pos θ) := by
  have hn := hθ.n_pos
  rw [isCircleAngleOrder_iff]
  refine ⟨hn, ?_, ?_, ?_⟩
  · dsimp [angleActS]
    split_ifs with h1
    · exact Real.two_pi_pos
    · have hn2 : n - 2 + 1 < n := by omega
      exact sub_pos.mpr (hθ.lt_two_pi_of_lt_last hn2)
  · intro a b hab
    have hblt := b.isLt
    have habv : a.val < b.val := hab
    by_cases hb : b.val + 1 = n
    · have ha : a.val + 1 ≠ n := by omega
      dsimp only [angleActS]; simp only [ha, hb, ↓reduceIte]
      exact sub_lt_self _ (hθ.pos _)
    · have ha : a.val + 1 ≠ n := by omega
      dsimp only [angleActS]; simp only [ha, hb, ↓reduceIte]
      refine sub_lt_sub_left (hθ.strictMono ?_) _
      change n - 2 - b.val < n - 2 - a.val
      omega
  · dsimp [angleActS]
    have hl : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simp [hl]

lemma angleGap_angleActP {n : ℕ} [NeZero n] {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (i : Fin n) :
    angleGap (angleActP hθ.n_pos θ) i = angleGap θ (i + 1) := by
  have hn := hθ.n_pos
  have hilt := i.isLt
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    simp only [zero_add]
    have h01 : ¬ ((0 : Fin 1).val + 1 < 1) := by omega
    simp only [angleGap, h01, ↓reduceDIte, angleActP]
    exact hθ.last_eq.symm
  · have h1lt : 1 < n := by omega
    have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h1lt
    by_cases hi : i.val + 1 < n
    · have hip1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hi]
      by_cases hi2 : i.val + 1 + 1 < n
      · have hip1_lt : (i + 1).val + 1 < n := by omega
        simp only [angleGap, hi, hip1_lt, ↓reduceDIte, angleActP, hi2]
        have hθ1 : θ ⟨i.val + 1, hi⟩ = θ (i + 1) := congrArg θ (Fin.ext hip1.symm)
        have hθ2 : θ ⟨(i + 1).val + 1, hip1_lt⟩ = θ ⟨i.val + 1 + 1, hi2⟩ :=
          congrArg θ (Fin.ext (by dsimp; omega))
        rw [hθ1, hθ2]; ring
      · have hn1' : i.val + 1 = n - 1 := by omega
        have hip1_not : ¬ ((i + 1).val + 1 < n) := by omega
        simp only [angleGap, hi, hip1_not, ↓reduceDIte, angleActP, hi2]
        have hlast : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
          Fin.ext hn1'
        rw [hlast, hθ.last_eq]
        ring
    · have hn1' : i.val = n - 1 := by omega
      have hip1 : i + 1 = ⟨0, hn⟩ := Fin.ext (by
        rw [Fin.val_add, h1val, hn1', Nat.sub_add_cancel hn, Nat.mod_self])
      rw [hip1]
      have h01 : (⟨0, hn⟩ : Fin n).val + 1 < n := h1lt
      simp only [angleGap, hi, h01, ↓reduceDIte, angleActP]

private lemma fin_neg_three_sub_val {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (i : Fin n) :
    (((-3 : Fin n) - i).val = if i.val + 2 < n then n - 3 - i.val
      else if i.val + 2 = n then n - 1 else n - 2) := by
  have hilt := i.isLt
  have hsum : ∀ x : Fin n, x + (i + 3) = 0 → (-3 : Fin n) - i = x := fun x hx ↦
    calc (-3 : Fin n) - i = (-3 : Fin n) - i + (x + (i + 3)) := by rw [hx, add_zero]
      _ = x := by abel
  have h3val : (3 : Fin n).val = 3 % n := Fin.val_ofNat n 3
  split_ifs with h1 h2
  · have hx := hsum ⟨n - 3 - i.val, by omega⟩ (Fin.ext (by
      rw [Fin.val_add, Fin.val_add, Nat.add_mod_mod]
      change ((n - 3 - i.val) + (i.val + (3 : Fin n).val)) % n = 0
      rw [h3val]
      by_cases hn3 : 3 < n
      · rw [Nat.mod_eq_of_lt hn3, show (n - 3 - i.val) + (i.val + 3) = n by omega, Nat.mod_self]
      · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
        · omega
        · have hi0 : i.val = 0 := by omega
          simp [hi0]))
    rw [hx]
  · have hx := hsum ⟨n - 1, by omega⟩ (Fin.ext (by
      rw [Fin.val_add, Fin.val_add, Nat.add_mod_mod]
      change ((n - 1) + (i.val + (3 : Fin n).val)) % n = 0
      rw [h3val]
      by_cases hn3 : 3 < n
      · rw [Nat.mod_eq_of_lt hn3, show n - 1 + (i.val + 3) = 2 * n by omega, Nat.mul_mod_left]
      · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
        · have hi0 : i.val = 0 := by omega
          simp [hi0]
        · have hi1 : i.val = 1 := by omega
          simp [hi1]))
    rw [hx]
  · have hi1 : i.val + 1 = n := by omega
    have hx := hsum ⟨n - 2, by omega⟩ (Fin.ext (by
      rw [Fin.val_add, Fin.val_add, Nat.add_mod_mod]
      change ((n - 2) + (i.val + (3 : Fin n).val)) % n = 0
      rw [h3val]
      by_cases hn3 : 3 < n
      · rw [Nat.mod_eq_of_lt hn3, show n - 2 + (i.val + 3) = 2 * n by omega, Nat.mul_mod_left]
      · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
        · have hi0 : i.val = 1 := by omega
          simp [hi0]
        · have hi2 : i.val = 2 := by omega
          simp [hi2]))
    rw [hx]

lemma angleGap_angleActS {n : ℕ} [NeZero n] {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (i : Fin n) :
    angleGap (angleActS hθ.n_pos θ) i = angleGap θ (-3 - i) := by
  have hn := hθ.n_pos
  have hilt := i.isLt
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i = 0 := Subsingleton.elim _ _
    have hneg : (-3 : Fin 1) - 0 = 0 := Subsingleton.elim _ _
    rw [hi0, hneg, angleGap_def, angleGap_def, angleActS_def]
    simp only [Fin.isValue, Fin.val_eq_zero, zero_add, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
      Fin.zero_eta]
    exact hθ.last_eq.symm
  · have hn2 : 2 ≤ n := by omega
    have hval := fin_neg_three_sub_val hn2 i
    by_cases h1 : i.val + 2 < n
    · have hi : i.val + 1 < n := by omega
      have hne1 : i.val + 1 ≠ n := by omega
      have hne2 : i.val + 1 + 1 ≠ n := by omega
      have hneg : (-3 : Fin n) - i = ⟨n - 3 - i.val, by omega⟩ :=
        Fin.ext (by simpa [h1] using hval)
      rw [hneg]
      have hneg_lt : (⟨n - 3 - i.val, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      simp only [angleGap, hi, hneg_lt, ↓reduceDIte, angleActS, hne1, hne2, ↓reduceIte]
      have hidx : (⟨n - 3 - i.val + 1, hneg_lt⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨n - 2 - (i.val + 1), by omega⟩ : Fin n) = ⟨n - 3 - i.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hidx2]; ring
    · by_cases h2 : i.val + 2 = n
      · have hi : i.val + 1 < n := by omega
        have hne1 : i.val + 1 ≠ n := by omega
        have heq2 : i.val + 1 + 1 = n := by omega
        have hneg : (-3 : Fin n) - i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
          Fin.ext (by simpa [h1, h2] using hval)
        rw [hneg]
        have hneg_not : ¬ ((⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).val + 1 < n) := by
          dsimp; omega
        simp only [angleGap, hi, hneg_not, ↓reduceDIte, angleActS, hne1, heq2, ↓reduceIte]
        have hidx0 : (⟨n - 2 - i.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
        rw [hidx0]; ring
      · have hi1 : i.val + 1 = n := by omega
        have hi_not : ¬ (i.val + 1 < n) := by omega
        have hneg : (-3 : Fin n) - i = ⟨n - 2, by omega⟩ :=
          Fin.ext (by simpa [h1, h2] using hval)
        rw [hneg]
        have hneg_lt : (⟨n - 2, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
        have h0eq : (⟨0, hn⟩ : Fin n).val + 1 ≠ n := by dsimp; omega
        simp only [angleGap, hi_not, hneg_lt, ↓reduceDIte, angleActS, h0eq, ↓reduceIte]
        have hidx_last : (⟨n - 2 + 1, hneg_lt⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx_sub : (⟨n - 2 - 0, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := rfl
        rw [hidx_last, hidx_sub, hθ.last_eq]

/-- Left dihedral action $\hat{g} \theta$ on $\mathcal{K}_0$ corresponding to $g = P^h S^l$. -/
noncomputable def dihedralAngle {n : ℕ} (hn : 0 < n) (g : DihedralGroup n) (θ : Fin n → ℝ) :
    Fin n → ℝ :=
  match g with
  | DihedralGroup.r a => (angleActP hn)^[a.val] θ
  | DihedralGroup.sr b => (angleActP hn)^[(-b).val] (angleActS hn θ)

lemma dihedralAngle_def {n : ℕ} (hn : 0 < n) (g : DihedralGroup n) (θ : Fin n → ℝ) :
    dihedralAngle hn g θ =
      match g with
      | DihedralGroup.r a => (angleActP hn)^[a.val] θ
      | DihedralGroup.sr b => (angleActP hn)^[(-b).val] (angleActS hn θ) := by
  rfl

lemma dihedralAngle_one {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    dihedralAngle hn (1 : DihedralGroup n) θ = θ := by
  change (angleActP hn)^[(0 : ZMod n).val] θ = θ
  simp

lemma dihedralAngle_r_one {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    dihedralAngle hn (DihedralGroup.r 1) θ =
      if n = 1 then θ else angleActP hn θ := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [dihedralAngle, h1]
  · simp only [dihedralAngle, hn1, ↓reduceIte]
    have : NeZero n := ⟨hn.ne'⟩
    have hval : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
    rw [hval, Function.iterate_one]

lemma dihedralAngle_sr_zero {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    dihedralAngle hn (DihedralGroup.sr 0) θ = angleActS hn θ := by
  simp [dihedralAngle]

private lemma iterate_angleActP_isCircleAngleOrder {n : ℕ} {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (k : ℕ) :
    IsCircleAngleOrder ((angleActP hθ.n_pos)^[k] θ) := by
  induction k with
  | zero => exact hθ
  | succ k ih => rw [Function.iterate_succ_apply']; exact angleActP_isCircleAngleOrder ih

theorem dihedralAngle_isCircleAngleOrder {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (g : DihedralGroup n) : IsCircleAngleOrder (dihedralAngle hθ.n_pos g θ) := by
  cases g with
  | r a => exact iterate_angleActP_isCircleAngleOrder hθ a.val
  | sr b =>
    exact iterate_angleActP_isCircleAngleOrder (angleActS_isCircleAngleOrder hθ) (-b).val

private lemma fin_ofNat_succ {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat,
    show (1 : Fin n).val = 1 % n from Fin.val_ofNat n 1, Nat.add_mod]

private lemma angleGap_iterate_angleActP {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (k : ℕ) (i : Fin n) :
    angleGap ((angleActP hθ.n_pos)^[k] θ) i = angleGap θ (i + Fin.ofNat n k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hiter := iterate_angleActP_isCircleAngleOrder hθ k
    rw [Function.iterate_succ_apply', angleGap_angleActP hiter, ih (i + 1), fin_ofNat_succ]
    congr 1; abel

private lemma fin_neg_zmod_val {n : ℕ} [NeZero n] (a : ZMod n) :
    Fin.ofNat n (-a).val = -⟨a.val, ZMod.val_lt a⟩ := by
  have hsum : Fin.ofNat n (-a).val + ⟨a.val, ZMod.val_lt a⟩ = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_zero, Nat.mod_add_mod]
    change (((-a).val + a.val) % n) = 0
    have h1 : (((-a).val + a.val : ℕ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_zero] at h2
    exact h2
  exact eq_neg_of_add_eq_zero_left hsum

private lemma fin_cast_zmod_add {n : ℕ} [NeZero n] (i : Fin n) (a : ZMod n) :
    i + Fin.ofNat n a.val = i + ⟨a.val, ZMod.val_lt a⟩ := by
  congr 1; apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt a)]

private lemma fin_zmod_val_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    (⟨(a + b).val, ZMod.val_lt _⟩ : Fin n) = ⟨a.val, ZMod.val_lt a⟩ + ⟨b.val, ZMod.val_lt b⟩ := by
  apply Fin.ext; change (a + b).val = (a.val + b.val) % n; rw [ZMod.val_add]

private lemma fin_zmod_val_sub {n : ℕ} [NeZero n] (b a : ZMod n) :
    (⟨(b - a).val, ZMod.val_lt _⟩ : Fin n) = ⟨b.val, ZMod.val_lt b⟩ - ⟨a.val, ZMod.val_lt a⟩ := by
  have h := fin_zmod_val_add (b - a) a
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm)

private lemma angleGap_dihedralAngle_r {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (a : ZMod n) (i : Fin n) :
    angleGap (dihedralAngle hθ.n_pos (DihedralGroup.r a) θ) i =
      angleGap θ (i + ⟨a.val, ZMod.val_lt a⟩) := by
  dsimp [dihedralAngle]
  rw [angleGap_iterate_angleActP hθ, fin_cast_zmod_add]

private lemma angleGap_dihedralAngle_sr {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (b : ZMod n) (i : Fin n) :
    angleGap (dihedralAngle hθ.n_pos (DihedralGroup.sr b) θ) i =
      angleGap θ (-3 - i + ⟨b.val, ZMod.val_lt b⟩) := by
  dsimp [dihedralAngle]
  rw [angleGap_iterate_angleActP (angleActS_isCircleAngleOrder hθ), angleGap_angleActS hθ,
    fin_neg_zmod_val]
  congr 1; abel

/-- Multiplication compatibility for the dihedral action on $\mathcal{K}_0$:
$\widehat{g h}\,\theta = \hat{g}(\hat{h}\,\theta)$. -/
theorem dihedralAngle_mul {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (g h : DihedralGroup n) :
    dihedralAngle hθ.n_pos (g * h) θ =
      dihedralAngle hθ.n_pos g (dihedralAngle hθ.n_pos h θ) := by
  have : NeZero n := ⟨hθ.n_pos.ne'⟩
  refine angleGap_inj (dihedralAngle_isCircleAngleOrder hθ (g * h))
    (dihedralAngle_isCircleAngleOrder (dihedralAngle_isCircleAngleOrder hθ h) g) fun i ↦ ?_
  have hh := dihedralAngle_isCircleAngleOrder hθ h
  cases g with
  | r a =>
    cases h with
    | r b =>
      rw [DihedralGroup.r_mul_r, angleGap_dihedralAngle_r hθ, angleGap_dihedralAngle_r hh,
        angleGap_dihedralAngle_r hθ, fin_zmod_val_add]
      congr 1; abel
    | sr b =>
      rw [DihedralGroup.r_mul_sr, angleGap_dihedralAngle_sr hθ, angleGap_dihedralAngle_r hh,
        angleGap_dihedralAngle_sr hθ, fin_zmod_val_sub]
      congr 1; abel
  | sr a =>
    cases h with
    | r b =>
      rw [DihedralGroup.sr_mul_r, angleGap_dihedralAngle_sr hθ, angleGap_dihedralAngle_sr hh,
        angleGap_dihedralAngle_r hθ, fin_zmod_val_add]
      congr 1; abel
    | sr b =>
      rw [DihedralGroup.sr_mul_sr, angleGap_dihedralAngle_r hθ, angleGap_dihedralAngle_sr hh,
        angleGap_dihedralAngle_sr hθ, fin_zmod_val_sub]
      congr 1; abel

lemma dihedralAngle_inv_left {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (g : DihedralGroup n) :
    dihedralAngle hθ.n_pos g⁻¹ (dihedralAngle hθ.n_pos g θ) = θ := by
  rw [← dihedralAngle_mul hθ g⁻¹ g, inv_mul_cancel, dihedralAngle_one]

lemma dihedralAngle_inv_right {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (g : DihedralGroup n) :
    dihedralAngle hθ.n_pos g (dihedralAngle hθ.n_pos g⁻¹ θ) = θ := by
  rw [← dihedralAngle_mul hθ g g⁻¹, mul_inv_cancel, dihedralAngle_one]

private lemma circlePos_angleActP {n : ℕ} [NeZero n] {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    circlePos (angleActP hθ.n_pos θ) =
      (planeRot (-θ ⟨0, hθ.n_pos⟩)).toLinearIsometry ∘ circlePos θ ∘ ⇑(dihedralP n) := by
  funext i
  have hilt := i.isLt
  rw [Function.comp_apply, Function.comp_apply, dihedralP_apply, circlePos_def, circlePos_def]
  change WithLp.toLp 2 ![Real.cos (angleActP hθ.n_pos θ i), Real.sin (angleActP hθ.n_pos θ i)] =
    planeRot (-θ ⟨0, hθ.n_pos⟩) (WithLp.toLp 2 ![Real.cos (θ (i + 1)), Real.sin (θ (i + 1))])
  rw [planeRot_circlePos]
  by_cases hi : i.val + 1 < n
  · have h1lt : 1 < n := by omega
    have hip1 : i + 1 = ⟨i.val + 1, hi⟩ := Fin.ext (by
      rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt hi])
    simp only [angleActP, hi, ↓reduceDIte, hip1, sub_eq_add_neg]
  · have hip1 : i + 1 = ⟨0, hθ.n_pos⟩ := Fin.ext (by
      by_cases hn1 : n = 1
      · subst hn1; omega
      · have h1lt : 1 < n := by omega
        rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt h1lt,
          show i.val = n - 1 by omega, Nat.sub_add_cancel hθ.n_pos, Nat.mod_self])
    simp only [angleActP, hi, ↓reduceDIte, hip1, add_neg_cancel, Real.cos_two_pi, Real.sin_two_pi,
      Real.cos_zero, Real.sin_zero]

private lemma circlePos_angleActS {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    circlePos (angleActS hθ.n_pos θ) =
      planeReflX.toLinearIsometry ∘ circlePos θ ∘ ⇑(dihedralS n hθ.n_pos) := by
  funext i
  have hilt := i.isLt
  rw [Function.comp_apply, Function.comp_apply, circlePos_def, circlePos_def]
  change WithLp.toLp 2 ![Real.cos (angleActS hθ.n_pos θ i), Real.sin (angleActS hθ.n_pos θ i)] =
    planeReflX (WithLp.toLp 2
      ![Real.cos (θ (dihedralS n hθ.n_pos i)), Real.sin (θ (dihedralS n hθ.n_pos i))])
  rw [planeReflX_circlePos]
  by_cases hi : i.val + 1 = n
  · have hilast : i = ⟨n - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hilast, dihedralS_apply_last hθ.n_pos, hθ.last_eq]
    have hlast_cond :
        ((⟨n - 1, Nat.sub_lt hθ.n_pos one_pos⟩ : Fin n).val + 1 = n) ↔ True :=
      iff_true_intro (Nat.sub_add_cancel hθ.n_pos)
    simp only [angleActS, hlast_cond, ↓reduceIte, Real.cos_two_pi, Real.sin_two_pi,
      sub_self, Real.cos_zero, Real.sin_zero]
  · have hilt' : i.val + 1 < n := by omega
    rw [dihedralS_apply_lt hθ.n_pos hilt']
    simp only [angleActS, hi, ↓reduceIte]

private lemma circlePos_iterate_angleActP {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (k : ℕ) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      circlePos ((angleActP hθ.n_pos)^[k] θ) =
        L.toLinearIsometry ∘ circlePos θ ∘ ⇑(dihedralP n ^ k) := by
  induction k with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ _, rfl⟩
  | succ k ih =>
    rcases ih with ⟨L, hL⟩
    have hiter := iterate_angleActP_isCircleAngleOrder hθ k
    refine ⟨L.trans (planeRot (-((angleActP hθ.n_pos)^[k] θ) ⟨0, hiter.n_pos⟩)), ?_⟩
    rw [Function.iterate_succ_apply', circlePos_angleActP hiter, hL, pow_succ]
    rfl

private lemma dihedralP_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (dihedralP n ^ k) i = i + Fin.ofNat n k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, dihedralP_apply, ih (i + 1), fin_ofNat_succ]
    abel

/-- Geometric equivariance: $\hat{g}\theta$ moves the unit-circle points by a planar linear
isometry $L$ and the vertex permutation $\sigma_{g^{-1}}$. -/
theorem circlePos_dihedralAngle {n : ℕ} [NeZero n] {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (g : DihedralGroup n) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      circlePos (dihedralAngle hθ.n_pos g θ) =
        L.toLinearIsometry ∘ circlePos θ ∘ ⇑(dihedralPerm n g⁻¹) := by
  cases g with
  | r a =>
    rcases circlePos_iterate_angleActP hθ a.val with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    dsimp [dihedralAngle]
    rw [hL]
    funext i
    change L.toLinearIsometry (circlePos θ ((dihedralP n ^ a.val) i)) =
      L.toLinearIsometry (circlePos θ (dihedralPerm n (DihedralGroup.r a)⁻¹ i))
    rw [dihedralP_pow_apply, fin_cast_zmod_add, dihedralPerm_r_inv_apply]
  | sr b =>
    rcases circlePos_iterate_angleActP (angleActS_isCircleAngleOrder hθ) (-b).val with ⟨L, hL⟩
    refine ⟨planeReflX.trans L, ?_⟩
    dsimp [dihedralAngle]
    rw [hL, circlePos_angleActS hθ]
    funext i
    change L.toLinearIsometry
        (planeReflX (circlePos θ (dihedralS n hθ.n_pos ((dihedralP n ^ (-b).val) i)))) =
      (planeReflX.trans L).toLinearIsometry
        (circlePos θ (dihedralPerm n (DihedralGroup.sr b)⁻¹ i))
    have hperm_i : dihedralS n hθ.n_pos ((dihedralP n ^ (-b).val) i) =
        dihedralPerm n (DihedralGroup.sr b)⁻¹ i := by
      rw [dihedralP_pow_apply, dihedralPerm_sr_inv_apply]
      apply (shift1ZModEquiv n).injective
      rw [shift1ZModEquiv_dihedralS, fin_cast_zmod_add, shift1ZModEquiv_add, shift1ZModEquiv_add,
        shift1ZModEquiv_dihedralS, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hperm_i]; rfl

/-- Exact dihedral invariance of the power-law self-potential:
$U_\alpha(g \cdot m, \hat{g}\,\theta) = U_\alpha(m, \theta)$. -/
theorem powerLawPotential_dihedral {n : ℕ} [NeZero n] (α : ℝ) (m : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) (g : DihedralGroup n) :
    powerLawPotential α (dihedralMass g m) (circlePos (dihedralAngle hθ.n_pos g θ)) =
      powerLawPotential α m (circlePos θ) := by
  rcases circlePos_dihedralAngle hθ g with ⟨L, hL⟩
  rw [hL, dihedralMass_def]
  have hcomp := powerLawPotential_comp_linearIsometry L.toLinearIsometry α
    (m ∘ ⇑(dihedralPerm n g⁻¹)) (circlePos θ ∘ ⇑(dihedralPerm n g⁻¹))
  exact hcomp.trans (powerLawPotential_comp_equiv (dihedralPerm n g⁻¹) α m (circlePos θ))

/-- Dihedral invariance of $\mathcal{CC}_0$: $(g \cdot m, \hat{g}\,\theta) \in \mathcal{CC}_0$ if
and only if $(m, \theta) \in \mathcal{CC}_0$. -/
theorem isCenteredCocircularCC_dihedral_iff {n : ℕ} [NeZero n] {α : ℝ} {m : Fin n → ℝ}
    {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) (g : DihedralGroup n) :
    IsCenteredCocircularCC α (dihedralMass g m) (dihedralAngle hθ.n_pos g θ) ↔
      IsCenteredCocircularCC α m θ := by
  have hcc_with : ∀ {g₀ : DihedralGroup n} {m₀ θ₀} (hθ₀ : IsCircleAngleOrder θ₀) (lam : ℝ),
      IsCenteredCosphericalPowerLawCentralConfigWith α (dihedralMass g₀ m₀)
          (circlePos (dihedralAngle hθ₀.n_pos g₀ θ₀)) 0 1 lam ↔
        IsCenteredCosphericalPowerLawCentralConfigWith α m₀ (circlePos θ₀) 0 1 lam := by
    intro g₀ m₀ θ₀ hθ₀ lam
    rcases circlePos_dihedralAngle hθ₀ g₀ with ⟨L, hL⟩
    rw [hL, dihedralMass_def]
    have hiso := isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff
      L.toLinearIsometry (α := α) (m := m₀ ∘ ⇑(dihedralPerm n g₀⁻¹))
      (q := circlePos θ₀ ∘ ⇑(dihedralPerm n g₀⁻¹)) (c₀ := 0) (R := 1) (lam := lam)
    simpa only [map_zero] using hiso.trans
      (isCenteredCosphericalPowerLawCentralConfigWith_comp_equiv_iff (dihedralPerm n g₀⁻¹)
        (α := α) (m := m₀) (q := circlePos θ₀) (c₀ := 0) (R := 1) (lam := lam))
  simp only [isCenteredCocircularCC_iff]
  constructor
  · rintro ⟨_, lam, h⟩
    exact ⟨hθ, lam, (hcc_with hθ lam).mp h⟩
  · rintro ⟨_, lam, h⟩
    exact ⟨dihedralAngle_isCircleAngleOrder hθ g, lam, (hcc_with hθ lam).mpr h⟩

end DihedralAction

/-! ### Symmetric matrix $H_\theta$ and quadratic-form identity -/

section QuadraticForm

/-- Symmetric inverse-distance matrix $(H_\theta)_{ij} = \|q_i(\theta) - q_j(\theta)\|^{-\alpha}$
for $i \ne j$ and $0$ on the diagonal. -/
noncomputable def potentialMatrix {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else ‖circlePos θ i - circlePos θ j‖ ^ (-α)

lemma potentialMatrix_def {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (i j : Fin n) :
    potentialMatrix α θ i j = if i = j then 0 else ‖circlePos θ i - circlePos θ j‖ ^ (-α) := by
  rfl

@[simp]
lemma potentialMatrix_self {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    potentialMatrix α θ i i = 0 := by simp [potentialMatrix_def]

lemma potentialMatrix_of_ne {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    potentialMatrix α θ i j = ‖circlePos θ i - circlePos θ j‖ ^ (-α) := by
  simp [potentialMatrix_def, hij]

lemma potentialMatrix_symm {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (i j : Fin n) :
    potentialMatrix α θ i j = potentialMatrix α θ j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [potentialMatrix_def, h, Ne.symm h, norm_sub_rev]

/-- Quadratic form $H_\theta(x) = x^T H_\theta x = \sum_{i, j} (H_\theta)_{ij} x_i x_j$. -/
noncomputable def potentialQuadForm {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * x i * x j

lemma potentialQuadForm_def {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (x : Fin n → ℝ) :
    potentialQuadForm α θ x =
      ∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * x i * x j := by
  rfl

lemma potentialQuadForm_eq_two_mul_sum_lt {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (x : Fin n → ℝ) :
    potentialQuadForm α θ x =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        x p.1 * x p.2 * ‖circlePos θ p.1 - circlePos θ p.2‖ ^ (-α) := by
  rw [potentialQuadForm_def]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n, potentialMatrix α θ i j * x i * x j) =
        ∑ j ∈ Finset.univ.erase i,
          x i * x j * ‖circlePos θ i - circlePos θ j‖ ^ (-α) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), potentialMatrix_self, zero_mul, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [potentialMatrix_of_ne α θ (Finset.ne_of_mem_erase hj).symm]
    ring
  simp_rw [hdiag]
  let F : Fin n → Fin n → ℝ := fun i j ↦ x i * x j * ‖circlePos θ i - circlePos θ j‖ ^ (-α)
  have hsum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (F p.1 p.2 + F p.2 p.1) := by
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    have hswap : (∑ p : Fin n × Fin n, if p.1 < p.2 then F p.2 p.1 else 0) =
        ∑ p : Fin n × Fin n, if p.2 < p.1 then F p.1 p.2 else 0 :=
      Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    have htrich : (∑ p : Fin n × Fin n,
        ((if p.1 < p.2 then F p.1 p.2 else 0) + if p.2 < p.1 then F p.1 p.2 else 0)) =
        ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then F p.1 p.2 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
    rw [htrich, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext b; simp [ne_comm]) (fun _ _ ↦ rfl)
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [F]
  rw [norm_sub_rev (circlePos θ p.2) (circlePos θ p.1)]
  ring

lemma potentialQuadForm_self_eq_two_mul_potential {n : ℕ} (α : ℝ) (θ : Fin n → ℝ)
    (m : Fin n → ℝ) :
    potentialQuadForm α θ m = 2 * powerLawPotential α m (circlePos θ) := by
  rw [potentialQuadForm_eq_two_mul_sum_lt, powerLawPotential_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]

/-- **Quadratic-form identity**: whenever $(m, \theta) \in \mathcal{CC}_0$ and $\sum_k y_k =
\sum_k m_k$ (in particular $y = g \cdot m$ for $g \in D_n$),
$$(y - m)^T H_\theta (y - m) = 2\bigl(U_\alpha(y, \theta) - U_\alpha(m, \theta)\bigr).$$ -/
theorem potentialQuadForm_sub_eq_two_mul_potential_sub {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {m y : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) (hsum : ∑ k, y k = ∑ k, m k) :
    potentialQuadForm α θ (y - m) =
      2 * (powerLawPotential α y (circlePos θ) - powerLawPotential α m (circlePos θ)) := by
  obtain ⟨_, _, lam, hrad⟩ :=
    (isCenteredCocircularCC_iff_deriv_and_radialSum hn hα hm).mp hcc
  have hbilin : ∀ u : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * u i * m j) =
        (2 * lam / α) * ∑ i : Fin n, u i := fun u ↦ by
    calc (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * u i * m j)
        = ∑ i : Fin n, u i * ∑ j : Fin n, potentialMatrix α θ i j * m j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ∑ i : Fin n, u i * (2 * lam / α) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), potentialMatrix_self, zero_mul,
              zero_add, ← hrad i]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [potentialMatrix_of_ne α θ (Finset.ne_of_mem_erase hj).symm,
              norm_sub_rev (circlePos θ i) (circlePos θ j), Real.rpow_neg (norm_nonneg _),
              div_eq_mul_inv, mul_comm]
      _ = (2 * lam / α) * ∑ i : Fin n, u i := by rw [← Finset.sum_mul, mul_comm]
  have hy_cross : (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * y i * m j) =
      2 * powerLawPotential α m (circlePos θ) := by
    rw [hbilin y, hsum, ← hbilin m, ← potentialQuadForm_def,
      potentialQuadForm_self_eq_two_mul_potential]
  have hsymm_cross : (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * m i * y j) =
      2 * powerLawPotential α m (circlePos θ) := by
    calc (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * m i * y j)
        = ∑ j : Fin n, ∑ i : Fin n, potentialMatrix α θ j i * y j * m i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [potentialMatrix_symm]; ring
      _ = 2 * powerLawPotential α m (circlePos θ) := hy_cross
  have hexpand : potentialQuadForm α θ (y - m) =
      potentialQuadForm α θ y -
        (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * y i * m j) -
        (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * m i * y j) +
        potentialQuadForm α θ m := by
    simp only [potentialQuadForm_def, Pi.sub_apply]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hexpand, potentialQuadForm_self_eq_two_mul_potential,
    potentialQuadForm_self_eq_two_mul_potential, hy_cross, hsymm_cross]
  ring

/-- Dihedral specialization of `potentialQuadForm_sub_eq_two_mul_potential_sub`:
$(g \cdot m - m)^T H_\theta (g \cdot m - m) = 2\bigl(U_\alpha(g \cdot m, \theta) -
U_\alpha(m, \theta)\bigr)$. -/
theorem potentialQuadForm_dihedral_sub_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (g : DihedralGroup n) :
    potentialQuadForm α θ (dihedralMass g m - m) =
      2 * (powerLawPotential α (dihedralMass g m) (circlePos θ) -
        powerLawPotential α m (circlePos θ)) :=
  potentialQuadForm_sub_eq_two_mul_potential_sub hn hα hm hcc (sum_dihedralMass g m)

end QuadraticForm

end Papers.arxiv_2407_04702

