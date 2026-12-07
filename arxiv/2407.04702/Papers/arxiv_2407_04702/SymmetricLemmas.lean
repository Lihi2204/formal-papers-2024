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

public import Papers.arxiv_2407_04702.CorsUniqueness
public import Papers.arxiv_2407_04702.KeyQuadri

/-!
# Symmetric-Ordering Criteria and Structural Lemmas for Three Special Masses

Formalization of Section `\label{sec:main}` (L270–505) of `arXiv:2407.04702v2`: special-mass and
symmetric-ordering definitions, `ZMod n` and dihedral-reflection criteria, dihedral and scaling
invariance, `(l, s, n - 1)` normal-form reduction, rotated cyclic quadrilateral inequality,
antipodal obstruction (`prop:threesp`), sign lemmas (`lemma:one-side`, `rmk:one-side`,
`lemma:two-sides`, `rmk:two-sides`), and two equal special masses (`prp:two-equal-masses`).

## Main declarations

- `IsThreeSpecialMasses`, `cyclicBetweenCount`, `ThreeBodiesOrderedSymmetrically`,
  `IsThreeSpecialMassesOrderedSymmetrically`, `threeBodiesOrderedSymmetrically_iff_zmod`,
  `isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr`,
  `threeBodiesOrderedSymmetrically_normal_iff`, `exists_threeSpecial_normal_form`,
  `keyquadri_potentialMatrix_rotated`.
- `not_isCenteredCocircularCC_of_threeSpecial_antipodal`,
  `not_isCenteredCocircularCC_threeSpecial_normal_of_antipodal` (`prop:threesp`).
- `threeSpecial_one_side`, `threeSpecial_one_side_rot_l`, `threeSpecial_one_side_rot_s`,
  `threeSpecial_two_sides`, `threeSpecial_two_sides_rot_l`, `threeSpecial_two_sides_rot_s`
  (`lemma:one-side`, `rmk:one-side`, `lemma:two-sides`, `rmk:two-sides`).
- `not_isCenteredCocircularCC_threeSpecial_normal_of_two_equal`,
  `not_isCenteredCocircularCC_of_threeSpecial_two_equal` (`prp:two-equal-masses`).

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v2`):
- Section `\label{sec:main}` (L270–505): `\label{fig:symmetric}`, and
  `\label{prp:two-equal-masses}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### Private cyclic-coordinate, cospherical scaling, and quadratic-form helpers -/

private lemma isCenteredCocircularCC_smul_mass_iff {n : ℕ} {r : ℝ} (hr : r ≠ 0) {α : ℝ}
    {m θ : Fin n → ℝ} : IsCenteredCocircularCC α (r • m) θ ↔ IsCenteredCocircularCC α m θ := by
  simp only [isCenteredCocircularCC_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨l, h⟩ ↦ ⟨r⁻¹ * l,
      (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hr).mp h⟩,
    fun ⟨l, h⟩ ↦ ⟨r * l, (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hr).mpr
      (by rwa [inv_mul_cancel_left₀ hr])⟩⟩

private def shift1ZMod {n : ℕ} (i : Fin n) : ZMod n := ((i.val + 1 : ℕ) : ZMod n)

private lemma shift1ZMod_injective {n : ℕ} :
    Function.Injective (shift1ZMod (n := n)) := fun i j hij ↦ by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  dsimp [shift1ZMod] at hij; push_cast at hij
  have hv := congrArg ZMod.val (add_right_cancel hij)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at hv; exact Fin.ext hv

private lemma shift1ZMod_add {n : ℕ} (i j : Fin n) :
    shift1ZMod (i + j) = shift1ZMod i + (j.val : ZMod n) := by
  dsimp [shift1ZMod]; rw [Fin.val_add]; push_cast; rw [ZMod.natCast_mod]; push_cast; ring

private lemma shift1ZMod_last {n : ℕ} [NeZero n] :
    shift1ZMod (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ : Fin n) = 0 := by
  dsimp [shift1ZMod]
  rw [show n - 1 + 1 = n by have := NeZero.pos n; omega, ZMod.natCast_self]

private lemma shift1ZMod_dihedralS {n : ℕ} [NeZero n] (i : Fin n) :
    shift1ZMod (dihedralS n (NeZero.pos n) i) = -shift1ZMod i := by
  dsimp [shift1ZMod]; have hilt := i.isLt
  by_cases h : i.val + 1 = n
  · rw [show i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ from Fin.ext (by dsimp; omega),
      dihedralS_apply_last (NeZero.pos n)]
    change (((n - 1 + 1 : ℕ) : ZMod n)) = -(((n - 1 + 1 : ℕ) : ZMod n))
    rw [Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self, neg_zero]
  · rw [dihedralS_apply_lt (NeZero.pos n) (by omega), eq_neg_iff_add_eq_zero]
    change (((n - 2 - i.val + 1 : ℕ) : ZMod n)) + ((i.val + 1 : ℕ) : ZMod n) = 0
    rw [← Nat.cast_add, show (n - 2 - i.val + 1) + (i.val + 1) = n by omega, ZMod.natCast_self]

private lemma shift1ZMod_dihedralPerm_sr_inv {n : ℕ} [NeZero n] (b : ZMod n) (i : Fin n) :
    shift1ZMod (dihedralPerm n (DihedralGroup.sr b)⁻¹ i) = b - shift1ZMod i := by
  rw [dihedralPerm_sr_inv_apply, shift1ZMod_add, shift1ZMod_dihedralS, ZMod.natCast_zmod_val]; ring

private lemma shift1ZMod_sum_eq_two_mul_iff {n : ℕ} (x y z : Fin n) :
    ((x.val : ZMod n) + (y.val : ZMod n) = 2 * (z.val : ZMod n)) ↔
      shift1ZMod x + shift1ZMod y = 2 * shift1ZMod z := by
  dsimp [shift1ZMod]; push_cast
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma zmod_natCast_eq_zero_of_lt_two_mul {n k : ℕ} (hk : k < 2 * n) (hk0 : 0 < k)
    (hz : (k : ZMod n) = 0) : k = n := by
  have hv := congrArg ZMod.val hz; rw [ZMod.val_natCast, ZMod.val_zero] at hv
  rcases Nat.dvd_of_mod_eq_zero hv with ⟨q, rfl⟩
  have hq : q = 1 := by
    by_contra h; rcases Nat.lt_or_gt_of_ne h with h0 | h2
    · obtain rfl : q = 0 := by omega
      simp at hk0
    · nlinarith
  rw [hq, mul_one]

private lemma zmod_two_mul_eq_at_most_two {n : ℕ} [NeZero n] (b x y z : ZMod n) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (hx : 2 * x = b) (hy : 2 * y = b) (hz : 2 * z = b) : False := by
  have h20 (u : ZMod n) (hu : u ≠ 0) (h2u : 2 * u = 0) : 2 * u.val = n :=
    zmod_natCast_eq_zero_of_lt_two_mul (by have := ZMod.val_lt u; omega)
      (by have := Nat.pos_of_ne_zero fun h ↦ hu ((ZMod.val_eq_zero u).mp h); omega)
      (by push_cast; rwa [ZMod.natCast_zmod_val])
  have h1 := h20 (y - x) (sub_ne_zero.mpr hxy.symm) (by linear_combination hy - hx)
  have h2 := h20 (z - x) (sub_ne_zero.mpr hxz.symm) (by linear_combination hz - hx)
  have hdiff : y - x = z - x := by
    rw [← ZMod.natCast_zmod_val (y - x), ← ZMod.natCast_zmod_val (z - x),
      show (y - x).val = (z - x).val by omega]
  exact hyz (by linear_combination hdiff)

private lemma exists_sr_dihedralMass_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (m : Fin n → ℝ) :
    (∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) (dihedralMass g m) = dihedralMass g m) ↔
      ∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) m = m := by
  have hconj (g₀ : DihedralGroup n) (b : ZMod n) :
      ∃ b' : ZMod n, g₀ * DihedralGroup.sr b = DihedralGroup.sr b' * g₀ := by
    rcases g₀ with a | a
    · exact ⟨b - 2 * a, by rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring⟩
    · exact ⟨2 * a - b, by rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr]; congr 1; ring⟩
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b', hb'⟩ := hconj g⁻¹ b; have h1 := congrArg (dihedralMass g⁻¹) hb
    rw [← dihedralMass_mul, ← dihedralMass_mul, hb', mul_assoc, inv_mul_cancel, mul_one,
      ← dihedralMass_mul, inv_mul_cancel, dihedralMass_one] at h1; exact ⟨b', h1⟩
  · obtain ⟨b', hb'⟩ := hconj g b; have h1 := congrArg (dihedralMass g) hb
    rw [← dihedralMass_mul, hb', dihedralMass_mul] at h1; exact ⟨b', h1⟩

private lemma card_triple_eq_three {n : ℕ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
    Finset.card_insert_of_notMem (by simp [hdist.2.1]), Finset.card_singleton]

private lemma pos_bg_witness_of_threeSpecial {n : ℕ} (hn : 3 ≤ n) {m : Fin n → ℝ}
    (hm : ∀ k, 0 < m k) {c : ℝ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) :
    ∃ c' : ℝ, 0 < c' ∧ m i₁ ≠ c' ∧ m i₂ ≠ c' ∧ m i₃ ≠ c' ∧
      ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c' := by
  by_cases hn4 : 4 ≤ n
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      rw [card_triple_eq_three hdist, Finset.card_univ, Fintype.card_fin]; omega :
      ({i₁, i₂, i₃} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₀
    exact ⟨c, heq k₀ hk₀.1 hk₀.2.1 hk₀.2.2 ▸ hm k₀, hne.1, hne.2.1, hne.2.2, heq⟩
  · obtain rfl : n = 3 := by omega
    let S := ∑ j : Fin 3, m j
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hm j).le
    have hlt (i : Fin 3) : m i < 1 + S := by
      have := Finset.single_le_sum (fun j _ ↦ (hm j).le) (Finset.mem_univ i); linarith
    refine ⟨1 + S, by linarith, (hlt i₁).ne, (hlt i₂).ne, (hlt i₃).ne, fun k hk1 hk2 hk3 ↦ ?_⟩
    have hk : k ∈ ({i₁, i₂, i₃} : Finset (Fin 3)) := (Finset.eq_univ_of_card _ (by
      rw [card_triple_eq_three hdist, Fintype.card_fin])) ▸ Finset.mem_univ k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl | rfl <;>
      contradiction

private lemma potentialQuadForm_fourPoint {n : ℕ} (α : ℝ) (θ : Fin n → ℝ)
    (p₁ q₁ p₂ q₂ : Fin n) (a b : ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, x i = (if i = p₁ then a else 0) - (if i = q₁ then a else 0) +
      (if i = p₂ then b else 0) - (if i = q₂ then b else 0)) :
    potentialQuadForm α θ x =
      -2 * a ^ 2 * potentialMatrix α θ p₁ q₁ - 2 * b ^ 2 * potentialMatrix α θ p₂ q₂ +
        2 * a * b * (potentialMatrix α θ p₁ p₂ + potentialMatrix α θ q₁ q₂ -
          potentialMatrix α θ p₁ q₂ - potentialMatrix α θ q₁ p₂) := by
  have hsum (F : Fin n → ℝ) : ∑ i : Fin n, F i * x i = a * (F p₁ - F q₁) + b * (F p₂ - F q₂) := by
    have hind (p : Fin n) (c : ℝ) : ∑ i : Fin n, F i * (if i = p then c else 0) = c * F p := by
      simp [mul_comm]
    simp only [hx, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hind]; ring
  rw [potentialQuadForm_def, show (∑ i : Fin n, ∑ j : Fin n, potentialMatrix α θ i j * x i * x j) =
      ∑ i : Fin n, (∑ j : Fin n, potentialMatrix α θ i j * x j) * x i from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)]
  rw [hsum (fun i ↦ ∑ j : Fin n, potentialMatrix α θ i j * x j), hsum (potentialMatrix α θ p₁),
    hsum (potentialMatrix α θ q₁), hsum (potentialMatrix α θ p₂), hsum (potentialMatrix α θ q₂),
    potentialMatrix_self, potentialMatrix_self, potentialMatrix_self, potentialMatrix_self,
    potentialMatrix_symm α θ q₁ p₁, potentialMatrix_symm α θ q₂ p₂, potentialMatrix_symm α θ p₂ p₁,
    potentialMatrix_symm α θ p₂ q₁, potentialMatrix_symm α θ q₂ p₁, potentialMatrix_symm α θ q₂ q₁]
  ring

private lemma dihedralMass_sr_zero_sub_self_normal {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (m : Fin n → ℝ) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1) :
    let l' : Fin n := ⟨n - 2 - l.val, by omega⟩; let s' : Fin n := ⟨n - 2 - s.val, by omega⟩
    ∀ i : Fin n, (dihedralMass (DihedralGroup.sr (0 : ZMod n)) m - m) i =
      (if i = l then 1 - m l else 0) - (if i = l' then 1 - m l else 0) +
        (if i = s then 1 - m s else 0) - (if i = s' then 1 - m s else 0) := by
  intro l' s' i; have hn0 := NeZero.pos n; have hl_lt : l.val < s.val := hls
  let S := dihedralS n hn0; let last : Fin n := ⟨n - 1, by omega⟩
  have hl_last : l ≠ last := Fin.ne_of_val_ne (by dsimp [last]; omega)
  have hs_last : s ≠ last := Fin.ne_of_val_ne (by dsimp [last]; omega)
  have hS_l' : S l' = l := by
    rw [dihedralS_apply_lt hn0 (by dsimp [l']; omega)]; exact Fin.ext (by dsimp [l']; omega)
  have hS_s' : S s' = s := by
    rw [dihedralS_apply_lt hn0 (by dsimp [s']; omega)]; exact Fin.ext (by dsimp [s']; omega)
  have hm_decomp (k : Fin n) : m k - 1 = (if k = l then m l - 1 else 0) +
      (if k = s then m s - 1 else 0) + (if k = last then m last - 1 else 0) := by
    rcases eq_or_ne k l with rfl | hkl; · simp [hls.ne, hl_last]
    rcases eq_or_ne k s with rfl | hks; · simp [hls.ne.symm, hs_last]
    rcases eq_or_ne k last with rfl | hkn
    · simp [hkl, hks]
    · simp [hkl, hks, hkn, hbg k hkl hks hkn]
  have hneg (P : Prop) [Decidable P] (x : ℝ) :
      (if P then 1 - x else 0) = -(if P then x - 1 else 0) := by split_ifs <;> ring
  rw [Pi.sub_apply, dihedralMass_sr_zero]
  have h1 := hm_decomp (S i); have h2 := hm_decomp i
  have he1 : S i = l ↔ i = l' := by rw [← hS_l', S.injective.eq_iff]
  have he2 : S i = s ↔ i = s' := by rw [← hS_s', S.injective.eq_iff]
  have hS_last : S last = last := dihedralS_apply_last hn0
  have he3 : S i = last ↔ i = last := by nth_rw 1 [← hS_last]; exact S.injective.eq_iff
  simp only [he1, he2, he3] at h1; simp only [hneg]; linarith

/-! ### Three special masses and symmetric ordering -/

/-- A mass vector `m : Fin n → ℝ` has **three special masses** if there exist a background mass
`c` and three distinct indices `i₁, i₂, i₃` whose masses differ from `c` while every other body
has mass `c`. -/
def IsThreeSpecialMasses {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ (c : ℝ) (i₁ i₂ i₃ : Fin n), i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
    m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧ ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c

lemma isThreeSpecialMasses_def {n : ℕ} (m : Fin n → ℝ) :
    IsThreeSpecialMasses m = (∃ (c : ℝ) (i₁ i₂ i₃ : Fin n), i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧ ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) := by rfl

@[simp, grind =]
lemma isThreeSpecialMasses_iff {n : ℕ} {m : Fin n → ℝ} :
    IsThreeSpecialMasses m ↔ (∃ (c : ℝ) (i₁ i₂ i₃ : Fin n), i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧ ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) := by rfl

/-- Number of intermediate bodies along the shorter circular arc between `a` and `b` in
`Fin n`. -/
def cyclicBetweenCount (n : ℕ) (a b : Fin n) : ℕ :=
  min ((b.val + n - a.val) % n) ((a.val + n - b.val) % n) - 1

lemma cyclicBetweenCount_def (n : ℕ) (a b : Fin n) : cyclicBetweenCount n a b =
    min ((b.val + n - a.val) % n) ((a.val + n - b.val) % n) - 1 := by rfl

@[simp]
lemma cyclicBetweenCount_self (n : ℕ) (a : Fin n) : cyclicBetweenCount n a a = 0 := by
  simp [cyclicBetweenCount_def]

lemma cyclicBetweenCount_comm (n : ℕ) (a b : Fin n) :
    cyclicBetweenCount n a b = cyclicBetweenCount n b a := by
  rw [cyclicBetweenCount_def, cyclicBetweenCount_def, min_comm]

/-- Three bodies `i₁, i₂, i₃` are **ordered symmetrically** if they are pairwise distinct and two
of them have equal mass and lie at equal circular distance (equal intermediate-body count) from
the third body. -/
def ThreeBodiesOrderedSymmetrically {n : ℕ} (m : Fin n → ℝ) (i₁ i₂ i₃ : Fin n) : Prop :=
  i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
    ((m i₁ = m i₂ ∧ cyclicBetweenCount n i₃ i₁ = cyclicBetweenCount n i₃ i₂) ∨
     (m i₂ = m i₃ ∧ cyclicBetweenCount n i₁ i₂ = cyclicBetweenCount n i₁ i₃) ∨
     (m i₁ = m i₃ ∧ cyclicBetweenCount n i₂ i₁ = cyclicBetweenCount n i₂ i₃))

lemma threeBodiesOrderedSymmetrically_def {n : ℕ} (m : Fin n → ℝ) (i₁ i₂ i₃ : Fin n) :
    ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃ = (i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      ((m i₁ = m i₂ ∧ cyclicBetweenCount n i₃ i₁ = cyclicBetweenCount n i₃ i₂) ∨
       (m i₂ = m i₃ ∧ cyclicBetweenCount n i₁ i₂ = cyclicBetweenCount n i₁ i₃) ∨
       (m i₁ = m i₃ ∧ cyclicBetweenCount n i₂ i₁ = cyclicBetweenCount n i₂ i₃))) := by rfl

@[simp, grind =]
lemma threeBodiesOrderedSymmetrically_iff {n : ℕ} {m : Fin n → ℝ} {i₁ i₂ i₃ : Fin n} :
    ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃ ↔ (i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      ((m i₁ = m i₂ ∧ cyclicBetweenCount n i₃ i₁ = cyclicBetweenCount n i₃ i₂) ∨
       (m i₂ = m i₃ ∧ cyclicBetweenCount n i₁ i₂ = cyclicBetweenCount n i₁ i₃) ∨
       (m i₁ = m i₃ ∧ cyclicBetweenCount n i₂ i₁ = cyclicBetweenCount n i₂ i₃))) := by rfl

/-- A mass vector `m` has **three special masses ordered symmetrically** if there exists a witness
`(c, i₁, i₂, i₃)` for `IsThreeSpecialMasses m` satisfying `ThreeBodiesOrderedSymmetrically`. -/
def IsThreeSpecialMassesOrderedSymmetrically {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ (c : ℝ) (i₁ i₂ i₃ : Fin n), i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
    m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧ (∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) ∧
    ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃

lemma isThreeSpecialMassesOrderedSymmetrically_def {n : ℕ} (m : Fin n → ℝ) :
    IsThreeSpecialMassesOrderedSymmetrically m = (∃ (c : ℝ) (i₁ i₂ i₃ : Fin n),
      i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧
      (∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) ∧
      ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃) := by rfl

@[simp, grind =]
lemma isThreeSpecialMassesOrderedSymmetrically_iff {n : ℕ} {m : Fin n → ℝ} :
    IsThreeSpecialMassesOrderedSymmetrically m ↔ (∃ (c : ℝ) (i₁ i₂ i₃ : Fin n),
      i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c ∧
      (∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) ∧
      ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃) := by rfl

private lemma cyclicStep_props {n : ℕ} (hn : 0 < n) {k i : Fin n} (hki : k ≠ i) :
    0 < (i.val + n - k.val) % n ∧ (i.val + n - k.val) % n < n ∧
      (k.val + n - i.val) % n = n - (i.val + n - k.val) % n ∧
      (((i.val + n - k.val) % n : ℕ) : ZMod n) = (i.val : ZMod n) - (k.val : ZMod n) := by
  have hklt := k.isLt; have hilt := i.isLt; have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
  by_cases hlt : k.val < i.val
  · have h1 : (i.val + n - k.val) % n = i.val - k.val := by
      rw [show i.val + n - k.val = (i.val - k.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
    rw [h1, eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel hlt.le]
  · have h1 : (i.val + n - k.val) % n = n - (k.val - i.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (k.val + n - i.val) % n = k.val - i.val := by
      rw [show k.val + n - i.val = (k.val - i.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [h1, eq_sub_iff_add_eq, ← Nat.cast_add,
      show n - (k.val - i.val) + k.val = n + i.val by omega, Nat.cast_add, ZMod.natCast_self,
      zero_add]

private lemma cyclicBetweenCount_eq_iff_zmod {n : ℕ} (hn : 0 < n) {k i j : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    cyclicBetweenCount n k i = cyclicBetweenCount n k j ↔
      (i.val : ZMod n) + (j.val : ZMod n) = 2 * (k.val : ZMod n) := by
  obtain ⟨hd1_pos, hd1_lt, hrev1, hz1⟩ := cyclicStep_props hn hki
  obtain ⟨hd2_pos, hd2_lt, hrev2, hz2⟩ := cyclicStep_props hn hkj
  set d₁ := (i.val + n - k.val) % n; set d₂ := (j.val + n - k.val) % n
  have hd1_ne_d2 : d₁ ≠ d₂ := fun heq ↦ by
    have hz : (i.val : ZMod n) - (k.val : ZMod n) = (j.val : ZMod n) - (k.val : ZMod n) := by
      rw [← hz1, ← hz2, heq]
    have hv := congrArg ZMod.val (sub_left_inj.mp hz)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hv; exact hij (Fin.ext hv)
  rw [cyclicBetweenCount_def, cyclicBetweenCount_def, hrev1, hrev2]
  have hm1 : 1 ≤ min d₁ (n - d₁) := Nat.le_min.mpr ⟨hd1_pos, by omega⟩
  have hm2 : 1 ≤ min d₂ (n - d₂) := Nat.le_min.mpr ⟨hd2_pos, by omega⟩
  refine ⟨fun hmin ↦ ?_, fun hz ↦ ?_⟩
  · have hsum_z : ((d₁ + d₂ : ℕ) : ZMod n) = 0 := by
      rw [show d₁ + d₂ = n by omega, ZMod.natCast_self]
    rw [Nat.cast_add, hz1, hz2] at hsum_z; linear_combination hsum_z
  · have hsum_n := zmod_natCast_eq_zero_of_lt_two_mul (by omega) (by omega)
      (by rw [Nat.cast_add, hz1, hz2]; linear_combination hz : ((d₁ + d₂ : ℕ) : ZMod n) = 0)
    have : min d₁ (n - d₁) = min d₂ (n - d₂) := by omega
    omega

/-- `ZMod n` arithmetic characterization of `ThreeBodiesOrderedSymmetrically`. -/
theorem threeBodiesOrderedSymmetrically_iff_zmod {n : ℕ} (m : Fin n → ℝ) (i₁ i₂ i₃ : Fin n) :
    ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃ ↔
      i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
        ((m i₁ = m i₂ ∧ (i₁.val : ZMod n) + (i₂.val : ZMod n) = 2 * (i₃.val : ZMod n)) ∨
         (m i₂ = m i₃ ∧ (i₂.val : ZMod n) + (i₃.val : ZMod n) = 2 * (i₁.val : ZMod n)) ∨
         (m i₁ = m i₃ ∧ (i₁.val : ZMod n) + (i₃.val : ZMod n) = 2 * (i₂.val : ZMod n))) := by
  by_cases hn : 0 < n
  · rw [threeBodiesOrderedSymmetrically_iff]
    refine and_congr_right fun h12 ↦ and_congr_right fun h23 ↦ and_congr_right fun h13 ↦ ?_
    rw [cyclicBetweenCount_eq_iff_zmod hn h13.symm h23.symm h12,
      cyclicBetweenCount_eq_iff_zmod hn h12 h13 h23,
      cyclicBetweenCount_eq_iff_zmod hn h12.symm h23 h13]
  · obtain rfl : n = 0 := by omega
    exact ⟨fun ⟨_, _⟩ ↦ Fin.elim0 i₁, fun ⟨_, _⟩ ↦ Fin.elim0 i₁⟩

/-- Under `3 ≤ n` and any special-mass witness `(c, i₁, i₂, i₃)`, symmetric ordering holds if
and only if `m` is fixed by some dihedral reflection `DihedralGroup.sr b`. -/
theorem isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr {n : ℕ} [NeZero n] (_hn : 3 ≤ n)
    {m : Fin n → ℝ} {c : ℝ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) :
    ThreeBodiesOrderedSymmetrically m i₁ i₂ i₃ ↔
      ∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) m = m := by
  rw [threeBodiesOrderedSymmetrically_iff_zmod]; constructor
  · rintro ⟨_, _, _, hcases⟩
    have hswap (p q r : Fin n) (hset : ∀ k, (k ≠ p ∧ k ≠ q ∧ k ≠ r) →
        (k ≠ i₁ ∧ k ≠ i₂ ∧ k ≠ i₃)) (hmpq : m p = m q)
        (hz : (p.val : ZMod n) + (q.val : ZMod n) = 2 * (r.val : ZMod n)) :
        ∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) m = m := by
      rw [shift1ZMod_sum_eq_two_mul_iff] at hz; refine ⟨2 * shift1ZMod r, funext fun k ↦ ?_⟩
      rw [dihedralMass_def, Function.comp_apply]
      set k' := dihedralPerm n (DihedralGroup.sr (2 * shift1ZMod r))⁻¹ k
      have hk' := shift1ZMod_dihedralPerm_sr_inv (2 * shift1ZMod r) k
      have hn (u v : Fin n) (h : shift1ZMod u + shift1ZMod v = 2 * shift1ZMod r) (hk : k' = u) :
          k = v := shift1ZMod_injective (by
        have := congrArg shift1ZMod hk; rw [hk'] at this; linear_combination -this - h)
      rcases eq_or_ne k r with rfl | hkr
      · exact congrArg m (shift1ZMod_injective (by rw [hk']; ring))
      rcases eq_or_ne k p with rfl | hkp
      · exact (congrArg m (shift1ZMod_injective (by rw [hk']; linear_combination -hz))).trans
          hmpq.symm
      rcases eq_or_ne k q with rfl | hkq
      · exact (congrArg m (shift1ZMod_injective (by rw [hk']; linear_combination -hz))).trans hmpq
      have h1 := hset k ⟨hkp, hkq, hkr⟩
      have h2 := hset k' ⟨fun h ↦ hkq (hn p q hz h),
        fun h ↦ hkp (hn q p (by linear_combination hz) h), fun h ↦ hkr (hn r r (by ring) h)⟩
      exact (heq k' h2.1 h2.2.1 h2.2.2).trans (heq k h1.1 h1.2.1 h1.2.2).symm
    rcases hcases with ⟨hm12, hz⟩ | ⟨hm23, hz⟩ | ⟨hm13, hz⟩
    exacts [hswap i₁ i₂ i₃ (fun _ h ↦ h) hm12 hz,
      hswap i₂ i₃ i₁ (fun _ ⟨a, b, d⟩ ↦ ⟨d, a, b⟩) hm23 hz,
      hswap i₁ i₃ i₂ (fun _ ⟨a, b, d⟩ ↦ ⟨a, d, b⟩) hm13 hz]
  · rintro ⟨b, hb⟩; refine ⟨hdist.1, hdist.2.1, hdist.2.2, ?_⟩
    let σ := dihedralPerm n (DihedralGroup.sr b)⁻¹
    have hσ_invol (k : Fin n) : σ (σ k) = k := by
      change (dihedralPerm n (DihedralGroup.sr b)⁻¹ * dihedralPerm n (DihedralGroup.sr b)⁻¹) k = k
      rw [← map_mul]; change dihedralPerm n (DihedralGroup.sr b * DihedralGroup.sr b) k = k
      rw [show DihedralGroup.sr b * DihedralGroup.sr b = 1 by
        rw [DihedralGroup.sr_mul_sr, sub_self]; rfl, map_one, Equiv.Perm.one_apply]
    have hm_inv (k : Fin n) : m (σ k) = m k := by
      have hk := congrFun hb k; rwa [dihedralMass_def, Function.comp_apply] at hk
    have hmem (x : Fin n) (hx : x = i₁ ∨ x = i₂ ∨ x = i₃) : σ x = i₁ ∨ σ x = i₂ ∨ σ x = i₃ := by
      have hmx : m (σ x) ≠ c := by rw [hm_inv]; rcases hx with rfl | rfl | rfl <;> simp [hne]
      by_contra hnot; push Not at hnot; exact hmx (heq (σ x) hnot.1 hnot.2.1 hnot.2.2)
    have hstep {p q r : Fin n} (hpq : σ p = q) (hrr : σ r = r) :
        m p = m q ∧ (p.val : ZMod n) + (q.val : ZMod n) = 2 * (r.val : ZMod n) :=
      ⟨by rw [← hm_inv _, hpq], (shift1ZMod_sum_eq_two_mul_iff _ _ _).mpr (by
        have hsr := congrArg shift1ZMod hrr; rw [shift1ZMod_dihedralPerm_sr_inv] at hsr
        have hsp := congrArg shift1ZMod hpq; rw [shift1ZMod_dihedralPerm_sr_inv] at hsp
        linear_combination hsr - hsp)⟩
    have hfix (x : Fin n) (hx : σ x = x) : 2 * shift1ZMod x = b := by
      have h := congrArg shift1ZMod hx; rw [shift1ZMod_dihedralPerm_sr_inv] at h
      linear_combination -h
    rcases hmem i₁ (Or.inl rfl) with h1 | h1 | h1
    · rcases hmem i₂ (Or.inr (Or.inl rfl)) with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) (σ.injective.ne hdist.1)
      · rcases hmem i₃ (Or.inr (Or.inr rfl)) with h3 | h3 | h3
        · exact absurd (h1.trans h3.symm) (σ.injective.ne hdist.2.2)
        · exact absurd (h2.trans h3.symm) (σ.injective.ne hdist.2.1)
        · exact False.elim (zmod_two_mul_eq_at_most_two b (shift1ZMod i₁) (shift1ZMod i₂)
            (shift1ZMod i₃) (shift1ZMod_injective.ne hdist.1) (shift1ZMod_injective.ne hdist.2.1)
            (shift1ZMod_injective.ne hdist.2.2) (hfix i₁ h1) (hfix i₂ h2) (hfix i₃ h3))
      · exact Or.inr (Or.inl (hstep h2 h1))
    · left; rcases hmem i₃ (Or.inr (Or.inr rfl)) with h3 | h3 | h3
      · exact absurd ((by rw [← h1, hσ_invol] : σ i₂ = i₁).trans h3.symm) (σ.injective.ne hdist.2.1)
      · exact absurd (h1.trans h3.symm) (σ.injective.ne hdist.2.2)
      · exact hstep h1 h3
    · right; right; rcases hmem i₂ (Or.inr (Or.inl rfl)) with h2 | h2 | h2
      · exact absurd ((by rw [← h1, hσ_invol] : σ i₃ = i₁).trans h2.symm)
          (σ.injective.ne hdist.2.1.symm)
      · exact hstep h1 h2
      · exact absurd (h1.trans h2.symm) (σ.injective.ne hdist.1)

/-- Canonical `(l, s, n - 1)` coordinate characterization of `ThreeBodiesOrderedSymmetrically`
in 1-based positions `l₁ = l.val + 1`, `s₁ = s.val + 1`, and `n`. -/
theorem threeBodiesOrderedSymmetrically_normal_iff {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℝ)
    {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n) :
    ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩ ↔
      (m l = m s ∧ (l.val + 1) + (s.val + 1) = n) ∨
      (m s = m ⟨n - 1, by omega⟩ ∧ 2 * (l.val + 1) = s.val + 1) ∨
      (m l = m ⟨n - 1, by omega⟩ ∧ 2 * (s.val + 1) = (l.val + 1) + n) := by
  let _ : NeZero n := ⟨by omega⟩; have hl_lt : l.val < s.val := hls
  have hzn (k : ℕ) (hk0 : 0 < k) (hk2 : k < 2 * n) : (k : ZMod n) = 0 ↔ k = n :=
    ⟨zmod_natCast_eq_zero_of_lt_two_mul hk2 hk0, fun h ↦ h ▸ ZMod.natCast_self n⟩
  rw [threeBodiesOrderedSymmetrically_iff_zmod, shift1ZMod_sum_eq_two_mul_iff l s _,
    shift1ZMod_sum_eq_two_mul_iff s _ l, shift1ZMod_sum_eq_two_mul_iff l _ s, shift1ZMod_last]
  have hc1 : shift1ZMod l + shift1ZMod s = 2 * (0 : ZMod n) ↔ (l.val + 1) + (s.val + 1) = n := by
    rw [show shift1ZMod l + shift1ZMod s = (((l.val + 1) + (s.val + 1) : ℕ) : ZMod n) by
        dsimp [shift1ZMod]; push_cast; ring,
      show (2 : ZMod n) * 0 = 0 by ring, hzn _ (by omega) (by omega)]
  have hc2 : shift1ZMod s + 0 = 2 * shift1ZMod l ↔ 2 * (l.val + 1) = s.val + 1 := by
    have hsub : ((n + (s.val + 1) - 2 * (l.val + 1) : ℕ) : ZMod n) =
        shift1ZMod s - 2 * shift1ZMod l := by
      rw [Nat.cast_sub (by omega)]; dsimp [shift1ZMod]; push_cast; rw [ZMod.natCast_self]; ring
    rw [add_zero, ← sub_eq_zero, ← hsub, hzn _ (by omega) (by omega)]; omega
  have hc3 : shift1ZMod l + 0 = 2 * shift1ZMod s ↔ 2 * (s.val + 1) = (l.val + 1) + n := by
    have hsub : ((2 * (s.val + 1) - (l.val + 1) : ℕ) : ZMod n) =
        2 * shift1ZMod s - shift1ZMod l := by
      rw [Nat.cast_sub (by omega)]; dsimp [shift1ZMod]; push_cast; ring
    rw [add_zero, eq_comm, ← sub_eq_zero, ← hsub, hzn _ (by omega) (by omega)]; omega
  have hs_last : s ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hl_last : l ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp only [hls.ne, hs_last, hl_last, ne_eq, not_false_eq_true, true_and, hc1, hc2, hc3]

/-- Dihedral invariance of `IsThreeSpecialMasses`. -/
theorem isThreeSpecialMasses_dihedral_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (m : Fin n → ℝ) : IsThreeSpecialMasses (dihedralMass g m) ↔ IsThreeSpecialMasses m := by
  have hmp (g₀ : DihedralGroup n) (m₀ : Fin n → ℝ)
      (h : IsThreeSpecialMasses m₀) : IsThreeSpecialMasses (dihedralMass g₀ m₀) := by
    rcases h with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq⟩
    let σ := dihedralPerm n g₀⁻¹
    have hσ (x : Fin n) : dihedralMass g₀ m₀ (σ.symm x) = m₀ x := by
      rw [dihedralMass_def, Function.comp_apply]; dsimp [σ]; rw [Equiv.apply_symm_apply]
    have hbg_img : ∀ k, k ≠ σ.symm i₁ → k ≠ σ.symm i₂ → k ≠ σ.symm i₃ →
        dihedralMass g₀ m₀ k = c := by
      intro k hk1 hk2 hk3
      rw [dihedralMass_def, Function.comp_apply]
      exact heq (σ k) (fun h ↦ hk1 (σ.eq_symm_apply.mpr h))
        (fun h ↦ hk2 (σ.eq_symm_apply.mpr h)) (fun h ↦ hk3 (σ.eq_symm_apply.mpr h))
    refine ⟨c, σ.symm i₁, σ.symm i₂, σ.symm i₃, σ.symm.injective.ne h12,
      σ.symm.injective.ne h23, σ.symm.injective.ne h13, by rwa [hσ], by rwa [hσ], by rwa [hσ],
      hbg_img⟩
  exact ⟨fun h ↦ by simpa [← dihedralMass_mul] using hmp g⁻¹ (dihedralMass g m) h, hmp g m⟩

/-- Dihedral invariance of `IsThreeSpecialMassesOrderedSymmetrically`. -/
theorem isThreeSpecialMassesOrderedSymmetrically_dihedral_iff {n : ℕ} [NeZero n]
    (g : DihedralGroup n) (m : Fin n → ℝ) :
    IsThreeSpecialMassesOrderedSymmetrically (dihedralMass g m) ↔
      IsThreeSpecialMassesOrderedSymmetrically m := by
  by_cases hn3 : 3 ≤ n
  · have h_iff (m₀ : Fin n → ℝ) : IsThreeSpecialMassesOrderedSymmetrically m₀ ↔
        IsThreeSpecialMasses m₀ ∧ ∃ b : ZMod n, dihedralMass (DihedralGroup.sr b) m₀ = m₀ :=
      ⟨fun ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3', heq, hsym⟩ ↦
        ⟨⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3', heq⟩,
          (isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn3 ⟨h12, h23, h13⟩
            ⟨hn1, hn2, hn3'⟩ heq).mp hsym⟩,
       fun ⟨⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3', heq⟩, hsr⟩ ↦
        ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3', heq,
          (isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn3 ⟨h12, h23, h13⟩
            ⟨hn1, hn2, hn3'⟩ heq).mpr hsr⟩⟩
    rw [h_iff, h_iff, isThreeSpecialMasses_dihedral_iff, exists_sr_dihedralMass_iff]
  · have hno (m₀ : Fin n → ℝ) : ¬ IsThreeSpecialMassesOrderedSymmetrically m₀ := by
      rintro ⟨_, i₁, i₂, i₃, h12, h23, h13, _⟩
      have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
      rw [card_triple_eq_three ⟨h12, h23, h13⟩, Fintype.card_fin] at hle; omega
    exact ⟨fun h ↦ absurd h (hno _), fun h ↦ absurd h (hno _)⟩

/-- Mass-scaling invariance of `IsThreeSpecialMasses`. -/
theorem isThreeSpecialMasses_smul_iff {n : ℕ} {r : ℝ} (hr : r ≠ 0) (m : Fin n → ℝ) :
    IsThreeSpecialMasses (r • m) ↔ IsThreeSpecialMasses m := by
  have hmp {r₀ : ℝ} {m₀ : Fin n → ℝ} (hr₀ : r₀ ≠ 0) (h : IsThreeSpecialMasses m₀) :
      IsThreeSpecialMasses (r₀ • m₀) := by
    rcases h with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq⟩
    exact ⟨r₀ * c, i₁, i₂, i₃, h12, h23, h13, fun h ↦ hn1 (mul_left_cancel₀ hr₀ h),
      fun h ↦ hn2 (mul_left_cancel₀ hr₀ h), fun h ↦ hn3 (mul_left_cancel₀ hr₀ h),
      fun k hk1 hk2 hk3 ↦ by simp [heq k hk1 hk2 hk3]⟩
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hr] using hmp (inv_ne_zero hr) h, hmp hr⟩

/-- Mass-scaling invariance of `IsThreeSpecialMassesOrderedSymmetrically`. -/
theorem isThreeSpecialMassesOrderedSymmetrically_smul_iff {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (m : Fin n → ℝ) :
    IsThreeSpecialMassesOrderedSymmetrically (r • m) ↔
      IsThreeSpecialMassesOrderedSymmetrically m := by
  have hmp {r₀ : ℝ} {m₀ : Fin n → ℝ} (hr₀ : r₀ ≠ 0)
      (h : IsThreeSpecialMassesOrderedSymmetrically m₀) :
      IsThreeSpecialMassesOrderedSymmetrically (r₀ • m₀) := by
    rcases h with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq, _, _, _, hcases⟩
    refine ⟨r₀ * c, i₁, i₂, i₃, h12, h23, h13, fun h ↦ hn1 (mul_left_cancel₀ hr₀ h),
      fun h ↦ hn2 (mul_left_cancel₀ hr₀ h), fun h ↦ hn3 (mul_left_cancel₀ hr₀ h),
      fun k hk1 hk2 hk3 ↦ by simp [heq k hk1 hk2 hk3], h12, h23, h13, ?_⟩
    rcases hcases with ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩
    exacts [Or.inl ⟨by simp [hm], hc⟩, Or.inr (Or.inl ⟨by simp [hm], hc⟩),
      Or.inr (Or.inr ⟨by simp [hm], hc⟩)]
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hr] using hmp (inv_ne_zero hr) h, hmp hr⟩

private def IsNormalSpecial {n : ℕ} (α : ℝ) (m : Fin n → ℝ) (l s : Fin n) (θ : Fin n → ℝ) : Prop :=
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
  (∀ k, 0 < m k) ∧ l < s ∧ s.val + 1 < n ∧
    (∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ → m k = 1) ∧
    m l ≠ 1 ∧ m s ≠ 1 ∧ m ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ ≠ 1 ∧ IsCenteredCocircularCC α m θ

private lemma exists_threeSpecial_normal_form_of_witness {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ} {i₁ i₂ i₃ : Fin n}
    (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃) (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) :
    ∃ (r : ℝ) (a : ZMod n) (l s : Fin n), 0 < r ∧
      IsNormalSpecial α (r • dihedralMass (DihedralGroup.r a) m) l s
        (dihedralAngle (by omega) (DihedralGroup.r a) θ) ∧
      (¬ IsThreeSpecialMassesOrderedSymmetrically m →
        ¬ ThreeBodiesOrderedSymmetrically (r • dihedralMass (DihedralGroup.r a) m)
          l s ⟨n - 1, by omega⟩) ∧
      ⟨n - 1, by omega⟩ + ⟨a.val, ZMod.val_lt a⟩ = i₃ ∧
      ((l + ⟨a.val, ZMod.val_lt a⟩ = i₁ ∧ s + ⟨a.val, ZMod.val_lt a⟩ = i₂) ∨
       (l + ⟨a.val, ZMod.val_lt a⟩ = i₂ ∧ s + ⟨a.val, ZMod.val_lt a⟩ = i₁)) := by
  obtain ⟨c', hc'_pos, hn1, hn2, hn3, heq'⟩ := pos_bg_witness_of_threeSpecial hn hm hdist hne heq
  let r := c'⁻¹; have hr : 0 < r := inv_pos.mpr hc'_pos
  let a : ZMod n := shift1ZMod i₃; let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hlast_shift : ⟨n - 1, by omega⟩ + d = i₃ := shift1ZMod_injective (by
    rw [shift1ZMod_add, shift1ZMod_last, zero_add, ZMod.natCast_zmod_val])
  let j₁ := i₁ - d; let j₂ := i₂ - d
  have hj1_add : j₁ + d = i₁ := sub_add_cancel i₁ d
  have hj2_add : j₂ + d = i₂ := sub_add_cancel i₂ d
  have hj12 : j₁ ≠ j₂ := fun h ↦ hdist.1 (by rw [← hj1_add, ← hj2_add, h])
  let l := min j₁ j₂; let s := max j₁ j₂
  have hls : l < s := by rcases lt_or_gt_of_ne hj12 with h | h <;> simp [l, s, h.le, h]
  have hs_last : s ≠ ⟨n - 1, by omega⟩ := by
    dsimp [s]; rcases max_choice j₁ j₂ with h | h <;> rw [h]
    exacts [fun e ↦ hdist.2.2 (by rw [← hj1_add, ← hlast_shift, e]),
      fun e ↦ hdist.2.1 (by rw [← hj2_add, ← hlast_shift, e])]
  have hsn : s.val + 1 < n := by
    have := s.isLt; have : s.val ≠ n - 1 := fun h ↦ hs_last (Fin.ext h); omega
  have hperm : (l + d = i₁ ∧ s + d = i₂) ∨ (l + d = i₂ ∧ s + d = i₁) := by
    rcases lt_or_gt_of_ne hj12 with h | h <;> [left; right] <;> simp [l, s, h.le, hj1_add, hj2_add]
  let g := DihedralGroup.r a; let m' := r • dihedralMass g m
  have hm'_def (k : Fin n) : m' k = r * m (k + d) := by
    simp [m', g, d, Pi.smul_apply, smul_eq_mul, dihedralMass_r_apply]
  have hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m' k = 1 := fun k hkl hks hkn ↦ by
    rw [hm'_def]
    have hkd1 : k + d ≠ i₁ := by
      rcases hperm with ⟨hl, _⟩ | ⟨_, hs⟩
      exacts [fun h ↦ hkl (add_right_cancel (h.trans hl.symm)),
        fun h ↦ hks (add_right_cancel (h.trans hs.symm))]
    have hkd2 : k + d ≠ i₂ := by
      rcases hperm with ⟨_, hs⟩ | ⟨hl, _⟩
      exacts [fun h ↦ hks (add_right_cancel (h.trans hs.symm)),
        fun h ↦ hkl (add_right_cancel (h.trans hl.symm))]
    rw [heq' (k + d) hkd1 hkd2 (fun h ↦ hkn (add_right_cancel (h.trans hlast_shift.symm))),
      inv_mul_cancel₀ hc'_pos.ne']
  have hne1 (u : Fin n) (hu : u + d = i₁ ∨ u + d = i₂ ∨ u + d = i₃) : m' u ≠ 1 := fun h ↦ by
    have heqc : m (u + d) = c' := by
      rw [hm'_def] at h; have := congrArg (c' * ·) h
      rwa [← mul_assoc, mul_inv_cancel₀ hc'_pos.ne', one_mul, mul_one] at this
    rcases hu with h1 | h2 | h3 <;> [rw [h1] at heqc; rw [h2] at heqc; rw [h3] at heqc]
    exacts [hn1 heqc, hn2 heqc, hn3 heqc]
  have hl1 := hne1 l (by
    rcases hperm with ⟨hl, _⟩ | ⟨hl, _⟩; exacts [Or.inl hl, Or.inr (Or.inl hl)])
  have hs1 := hne1 s (by
    rcases hperm with ⟨_, hs⟩ | ⟨_, hs⟩; exacts [Or.inr (Or.inl hs), Or.inl hs])
  have hn1' := hne1 ⟨n - 1, by omega⟩ (Or.inr (Or.inr hlast_shift))
  have hcc' := (isCenteredCocircularCC_smul_mass_iff hr.ne').mpr
    ((isCenteredCocircularCC_dihedral_iff (isCenteredCocircularCC_iff.mp hcc).1 g).mpr hcc)
  have hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m →
      ¬ ThreeBodiesOrderedSymmetrically m' l s ⟨n - 1, by omega⟩ := fun hno hsym ↦ hno (by
    have hsym' : IsThreeSpecialMassesOrderedSymmetrically m' :=
      ⟨1, l, s, ⟨n - 1, by omega⟩, hsym.1, hsym.2.1, hsym.2.2.1, hl1, hs1, hn1', hbg, hsym⟩
    rwa [isThreeSpecialMassesOrderedSymmetrically_smul_iff hr.ne',
      isThreeSpecialMassesOrderedSymmetrically_dihedral_iff] at hsym')
  have hm'_pos : ∀ k, 0 < m' k := fun k ↦ by rw [hm'_def]; exact mul_pos hr (hm _)
  exact ⟨r, a, l, s, hr, ⟨hm'_pos, hls, hsn, hbg, hl1, hs1, hn1', hcc'⟩, hns, hlast_shift, hperm⟩

/-- Reduction of any centered co-circular central configuration with three special masses to
canonical `(l, s, n - 1)` normal form with background mass `1`. -/
theorem exists_threeSpecial_normal_form {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (hsp : IsThreeSpecialMasses m)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ) :
    ∃ (r : ℝ) (g : DihedralGroup n) (l s : Fin n),
      0 < r ∧ l < s ∧ s.val + 1 < n ∧
      let m' := r • dihedralMass g m
      (∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m' k = 1) ∧
      m' l ≠ 1 ∧ m' s ≠ 1 ∧ m' ⟨n - 1, by omega⟩ ≠ 1 ∧ (∀ k, 0 < m' k) ∧
      IsCenteredCocircularCC α m' (dihedralAngle (by omega) g θ) ∧
      (¬ IsThreeSpecialMassesOrderedSymmetrically m →
        ¬ ThreeBodiesOrderedSymmetrically m' l s ⟨n - 1, by omega⟩) := by
  rcases hsp with ⟨c, i₁, i₂, i₃, h12, h23, h13, hn1, hn2, hn3, heq⟩
  obtain ⟨r, a, l, s, hr, ⟨hm', hls, hsn, hbg, hl1, hs1, hn1', hcc'⟩, hns, _⟩ :=
    exists_threeSpecial_normal_form_of_witness hn hm ⟨h12, h23, h13⟩ ⟨hn1, hn2, hn3⟩ heq hcc
  exact ⟨r, DihedralGroup.r a, l, s, hr, hls, hsn, hbg, hl1, hs1, hn1', hm', hcc', hns⟩

/-- Rotated cyclic quadrilateral inverse-power inequality on `potentialMatrix`:
`(H_θ)_{ik} + (H_θ)_{jl} - ((H_θ)_{ij} + (H_θ)_{kl}) < 0` for `i < j < k < l`. -/
theorem keyquadri_potentialMatrix_rotated {n : ℕ} {α : ℝ} (hα : 0 < α) {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    potentialMatrix α θ i k + potentialMatrix α θ j l -
      (potentialMatrix α θ i j + potentialMatrix α θ k l) < 0 := by
  rw [potentialMatrix_of_ne α θ (hij.trans hjk).ne, potentialMatrix_of_ne α θ (hjk.trans hkl).ne,
    potentialMatrix_of_ne α θ hij.ne, potentialMatrix_of_ne α θ hkl.ne]
  have hkq := keyquadri_angles hα (a := θ j) (b := θ k) (c := θ l) (d := θ i + 2 * π)
    (hθ.strictMono hjk) (hθ.strictMono hkl)
    (by linarith [hθ.pos i, hθ.le_two_pi l]) (by linarith [hθ.strictMono hij])
  dsimp only at hkq
  have hpt : (WithLp.toLp 2 ![Real.cos (θ i + 2 * π), Real.sin (θ i + 2 * π)] :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)] := by
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hpt] at hkq; simp only [circlePos_def]
  rw [norm_sub_rev (WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)]) _,
    norm_sub_rev (WithLp.toLp 2 ![Real.cos (θ i), Real.sin (θ i)]) _]; linarith

/-! ### Private dihedral symmetry helpers on `(l, s, n - 1)` normal form -/

private lemma normal_dihedral_props {n : ℕ} [NeZero n] {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ) (g : DihedralGroup n)
    {l' s' : Fin n} (hl's' : l' < s') (hs'n : s'.val + 1 < n)
    (hmem : ∀ k, (k = l' ∨ k = s' ∨ k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) →
      dihedralPerm n g⁻¹ k = l ∨ dihedralPerm n g⁻¹ k = s ∨
        dihedralPerm n g⁻¹ k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) :
    IsNormalSpecial α (dihedralMass g m) l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      (¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ →
        ¬ ThreeBodiesOrderedSymmetrically (dihedralMass g m) l' s'
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  have hl_lt : l.val < s.val := hls; have hl'_lt : l'.val < s'.val := hl's'
  have hn3 : 3 ≤ n := by omega
  let σ := dihedralPerm n g⁻¹; let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hS : ({l, s, last} : Finset (Fin n)).card = 3 := card_triple_eq_three
    ⟨hls.ne, Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
  have hS' : ({l', s', last} : Finset (Fin n)).card = 3 := card_triple_eq_three
    ⟨hl's'.ne, Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
  have himg : ({l', s', last} : Finset (Fin n)).image σ = {l, s, last} := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [Finset.card_image_of_injective _ σ.injective, hS, hS'])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; exact hmem k hk
  have hbg' : ∀ k, k ≠ l' → k ≠ s' → k ≠ last → dihedralMass g m k = 1 := fun k hkl hks hkn ↦ by
    rw [dihedralMass_def, Function.comp_apply]
    have hnot (u : Fin n) (hu : u = l ∨ u = s ∨ u = last) (h : σ k = u) : False := by
      have hmem' : σ k ∈ ({l', s', last} : Finset (Fin n)).image σ := by
        rw [himg, h]; rcases hu with rfl | rfl | rfl <;> simp
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmem'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl
      exacts [hkl (σ.injective hv_eq).symm, hks (σ.injective hv_eq).symm,
        hkn (σ.injective hv_eq).symm]
    exact hbg (σ k) (fun h ↦ hnot l (Or.inl rfl) h) (fun h ↦ hnot s (Or.inr (Or.inl rfl)) h)
      (fun h ↦ hnot last (Or.inr (Or.inr rfl)) h)
  have hne' (k : Fin n) (hk : k = l' ∨ k = s' ∨ k = last) : dihedralMass g m k ≠ 1 := by
    rw [dihedralMass_def, Function.comp_apply]; rcases hmem k hk with h | h | h <;> rw [h]
    exacts [hl1, hs1, hn1]
  have hl'1 := hne' l' (Or.inl rfl); have hs'1 := hne' s' (Or.inr (Or.inl rfl))
  have hn'1 := hne' last (Or.inr (Or.inr rfl))
  have hcc' := (isCenteredCocircularCC_dihedral_iff (isCenteredCocircularCC_iff.mp hcc).1 g).mpr hcc
  have hns' : ¬ ThreeBodiesOrderedSymmetrically m l s last →
      ¬ ThreeBodiesOrderedSymmetrically (dihedralMass g m) l' s' last := fun hno hsym ↦ by
    have hiff1 := isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn3 ⟨hls.ne,
      Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
      ⟨hl1, hs1, hn1⟩ hbg
    have hiff2 := isThreeSpecialMassesOrderedSymmetrically_iff_exists_sr hn3 ⟨hl's'.ne,
      Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [last]; omega)⟩
      ⟨hl'1, hs'1, hn'1⟩ hbg'
    exact hno (hiff1.mpr ((exists_sr_dihedralMass_iff g m).mp (hiff2.mp hsym)))
  exact ⟨⟨fun k ↦ by rw [dihedralMass_def, Function.comp_apply]; exact hm _,
    hl's', hs'n, hbg', hl'1, hs'1, hn'1, hcc'⟩, hns'⟩

private lemma normal_sr_zero_props {n : ℕ} [NeZero n] {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ) :
    have hls := hN.2.1; have hsn := hN.2.2.1
    let g := DihedralGroup.sr (0 : ZMod n); let m' := dihedralMass g m
    let l' : Fin n := ⟨n - 2 - s.val, by have : l.val < s.val := hls; omega⟩
    let s' : Fin n := ⟨n - 2 - l.val, by have : l.val < s.val := hls; omega⟩
    IsNormalSpecial α m' l' s' (dihedralAngle (NeZero.pos n) g θ) ∧ m' l' = m s ∧ m' s' = m l ∧
      (¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ →
        ¬ ThreeBodiesOrderedSymmetrically m' l' s' ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := by
  have hls := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  have hl_lt : l.val < s.val := hls
  let l' : Fin n := ⟨n - 2 - s.val, by omega⟩; let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hp_l' : dihedralPerm n (DihedralGroup.sr (0 : ZMod n))⁻¹ l' = s := by
    rw [dihedralPerm_sr_zero_inv, dihedralS_apply_lt hn0 (by dsimp [l']; omega)]
    exact Fin.ext (by dsimp [l']; omega)
  have hp_s' : dihedralPerm n (DihedralGroup.sr (0 : ZMod n))⁻¹ s' = l := by
    rw [dihedralPerm_sr_zero_inv, dihedralS_apply_lt hn0 (by dsimp [s']; omega)]
    exact Fin.ext (by dsimp [s']; omega)
  obtain ⟨hN', hns'⟩ := normal_dihedral_props hN (DihedralGroup.sr (0 : ZMod n))
    (show l' < s' by change n - 2 - s.val < n - 2 - l.val; omega) (by dsimp [s']; omega)
    (by rintro k (rfl | rfl | rfl)
        exacts [Or.inr (Or.inl hp_l'), Or.inl hp_s',
          Or.inr (Or.inr (by rw [dihedralPerm_sr_zero_inv]; exact dihedralS_apply_last hn0))])
  exact ⟨hN', by rw [dihedralMass_def, Function.comp_apply, hp_l'],
    by rw [dihedralMass_def, Function.comp_apply, hp_s'], hns'⟩

private lemma normal_rot_l_props {n : ℕ} [NeZero n] {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ) :
    have hls := hN.2.1; have hsn := hN.2.2.1
    let g := DihedralGroup.r ((l.val + 1 : ℕ) : ZMod n); let m' := dihedralMass g m
    let l' : Fin n := ⟨s.val - l.val - 1, by have : l.val < s.val := hls; omega⟩
    let s' : Fin n := ⟨n - 2 - l.val, by have : l.val < s.val := hls; omega⟩
    IsNormalSpecial α m' l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      m' l' = m s ∧ m' s' = m ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ∧
      (¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ →
        ¬ ThreeBodiesOrderedSymmetrically m' l' s' ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := by
  have hls := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  have hl_lt : l.val < s.val := hls
  let a : ZMod n := ((l.val + 1 : ℕ) : ZMod n); let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hd : d.val = l.val + 1 := by dsimp [d, a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let l' : Fin n := ⟨s.val - l.val - 1, by omega⟩; let s' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hl' : l' + d = s := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [l']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs' : s' + d = ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [s']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hlast : (⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : Fin n) + d = l := Fin.ext (by
    rw [Fin.val_add, hd, show n - 1 + (l.val + 1) = l.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt])
  obtain ⟨hN', hns'⟩ := normal_dihedral_props hN (DihedralGroup.r a)
    (show l' < s' by change s.val - l.val - 1 < n - 2 - l.val; omega) (by dsimp [s']; omega)
    (by rintro k (rfl | rfl | rfl) <;> rw [dihedralPerm_r_inv_apply]
        exacts [Or.inr (Or.inl hl'), Or.inr (Or.inr hs'), Or.inl hlast])
  exact ⟨hN', by rw [dihedralMass_r_apply, hl'], by rw [dihedralMass_r_apply, hs'], hns'⟩

private lemma normal_rot_s_props {n : ℕ} [NeZero n] {α : ℝ} {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ) :
    have hls := hN.2.1; have hsn := hN.2.2.1
    let g := DihedralGroup.r ((s.val + 1 : ℕ) : ZMod n); let m' := dihedralMass g m
    let l' : Fin n := ⟨n - 2 - s.val, by have : l.val < s.val := hls; omega⟩
    let s' : Fin n := ⟨l.val + n - s.val - 1, by have : l.val < s.val := hls; omega⟩
    IsNormalSpecial α m' l' s' (dihedralAngle (NeZero.pos n) g θ) ∧
      m' l' = m ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ∧ m' s' = m l ∧
      (¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ →
        ¬ ThreeBodiesOrderedSymmetrically m' l' s' ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := by
  have hls := hN.2.1; have hsn := hN.2.2.1; have hn0 := NeZero.pos n
  have hl_lt : l.val < s.val := hls
  let a : ZMod n := ((s.val + 1 : ℕ) : ZMod n); let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hd : d.val = s.val + 1 := by dsimp [d, a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let l' : Fin n := ⟨n - 2 - s.val, by omega⟩; let s' : Fin n := ⟨l.val + n - s.val - 1, by omega⟩
  have hl' : l' + d = ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [l']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs' : s' + d = l := Fin.ext (by
    rw [Fin.val_add, hd]; dsimp [s']
    rw [show l.val + n - s.val - 1 + (s.val + 1) = l.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt])
  have hlast : (⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : Fin n) + d = s := Fin.ext (by
    rw [Fin.val_add, hd, show n - 1 + (s.val + 1) = s.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt])
  obtain ⟨hN', hns'⟩ := normal_dihedral_props hN (DihedralGroup.r a)
    (show l' < s' by change n - 2 - s.val < l.val + n - s.val - 1; omega) (by dsimp [s']; omega)
    (by rintro k (rfl | rfl | rfl) <;> rw [dihedralPerm_r_inv_apply]
        exacts [Or.inr (Or.inr hl'), Or.inl hs', Or.inr (Or.inl hlast)])
  exact ⟨hN', by rw [dihedralMass_r_apply, hl'], by rw [dihedralMass_r_apply, hs'], hns'⟩

/-! ### Proposition `prop:threesp`: antipodal special masses -/

private lemma not_normal_of_half_s {n : ℕ} {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hs_half : 2 * (s.val + 1) = n) : False := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, _, _, hcc⟩
  have hl_lt : l.val < s.val := hls; let _ : NeZero n := ⟨by omega⟩
  have hθ := (isCenteredCocircularCC_iff.mp hcc).1; let l' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hx : ∀ i : Fin n, (dihedralMass (DihedralGroup.sr (0 : ZMod n)) m - m) i =
      (if i = l then 1 - m l else 0) - (if i = l' then 1 - m l else 0) := fun i ↦ by
    rw [dihedralMass_sr_zero_sub_self_normal (by omega) m hls hsn hbg,
      show (⟨n - 2 - s.val, by omega⟩ : Fin n) = s from Fin.ext (by dsimp; omega)]; ring
  exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm _ (potentialQuadForm_pair_neg hθ
    (sub_ne_zero.mpr hl1.symm) (Fin.ne_of_val_ne (by dsimp [l']; omega)) _ hx) hcc

private lemma not_normal_of_half_l {n : ℕ} {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hl_half : 2 * (l.val + 1) = n) : False := by
  have hl_lt : l.val < s.val := hN.2.1; have hsn := hN.2.2.1; let _ : NeZero n := ⟨by omega⟩
  exact not_normal_of_half_s hα (normal_sr_zero_props hN).1 (by dsimp; omega)

/-- **Normalized `prop:threesp`**: in canonical `(l, s, n - 1)` normal form, if two of the three
special bodies are antipodal (`2 * (s₁ - l₁) = n`, `2 * (n - s₁) = n`, or `2 * (n - l₁) = n`),
then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_threeSpecial_normal_of_antipodal {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hant : 2 * (s.val + 1 - (l.val + 1)) = n ∨
      2 * (n - (s.val + 1)) = n ∨ 2 * (n - (l.val + 1)) = n) {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc; let hN : IsNormalSpecial α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  have hl_lt : l.val < s.val := hls; let _ : NeZero n := ⟨by omega⟩
  rcases hant with hls_ant | hsn_ant | hln_ant
  · exact not_normal_of_half_l hα (normal_rot_l_props hN).1 (by dsimp; omega)
  · exact not_normal_of_half_s hα hN (by omega)
  · exact not_normal_of_half_l hα hN (by omega)

/-- **Proposition `prop:threesp`**: if `n` is even, `m` has three special masses with witness
`(c, i₁, i₂, i₃)`, and two of the special bodies are separated by `n / 2 - 1` bodies on the
circle, then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_of_threeSpecial_antipodal {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {c : ℝ} {i₁ i₂ i₃ : Fin n} (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃)
    (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c) (heven : Even n)
    (hant : cyclicBetweenCount n i₁ i₂ = n / 2 - 1 ∨
      cyclicBetweenCount n i₂ i₃ = n / 2 - 1 ∨ cyclicBetweenCount n i₁ i₃ = n / 2 - 1)
    {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  have hn : 3 ≤ n := by
    have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
    rw [card_triple_eq_three hdist, Fintype.card_fin] at hle; exact hle
  rcases heven with ⟨h, rfl⟩; let _ : NeZero (h + h) := ⟨by omega⟩
  obtain ⟨r, a, l, s, _, ⟨hm', hls, hsn, hbg, hl1, hs1, hn1, hcc'⟩, _, hlast, hperm⟩ :=
    exists_threeSpecial_normal_form_of_witness hn hm hdist hne heq hcc
  let d : Fin (h + h) := ⟨a.val, ZMod.val_lt a⟩
  have hpair (p q : Fin (h + h)) (hpq : p < q)
      (hcnt : cyclicBetweenCount (h + h) (p + d) (q + d) = (h + h) / 2 - 1) :
      2 * (q.val + 1 - (p.val + 1)) = h + h := by
    obtain ⟨hd_pos, _, hrev, hz⟩ :=
      cyclicStep_props (by omega : 0 < h + h) (fun e ↦ hpq.ne (add_right_cancel e))
    rw [cyclicBetweenCount_def, hrev, show (h + h) / 2 = h by omega] at hcnt
    have hm_pos : 1 ≤ min (((q + d).val + (h + h) - (p + d).val) % (h + h))
        (h + h - ((q + d).val + (h + h) - (p + d).val) % (h + h)) :=
      Nat.le_min.mpr ⟨hd_pos, by omega⟩
    rw [show ((q + d).val + (h + h) - (p + d).val) % (h + h) = h by omega] at hz
    have hz_add (u : Fin (h + h)) :
        (u.val : ZMod (h + h)) + (d.val : ZMod (h + h)) = ((u + d).val : ZMod (h + h)) := by
      rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
    have hpq_lt : p.val < q.val := hpq
    have hqp_z : ((q.val - p.val : ℕ) : ZMod (h + h)) = (h : ZMod (h + h)) := by
      rw [Nat.cast_sub hpq_lt.le]; linear_combination -hz + hz_add q - hz_add p
    have hv := congrArg ZMod.val hqp_z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hlast_p {p : Fin (h + h)} (hp : p < ⟨h + h - 1, by omega⟩)
      (hc : cyclicBetweenCount (h + h) (p + d) i₃ = (h + h) / 2 - 1) :
      2 * (h + h - (p.val + 1)) = h + h := by
    have h2 := hpair p ⟨h + h - 1, by omega⟩ hp (by rwa [hlast]); dsimp only at h2; omega
  have hl_last : l < ⟨h + h - 1, by omega⟩ := by
    change l.val < h + h - 1; have : l.val < s.val := hls; omega
  have hs_last : s < ⟨h + h - 1, by omega⟩ := by change s.val < h + h - 1; omega
  refine not_isCenteredCocircularCC_threeSpecial_normal_of_antipodal hn hα hm' hls hsn
    hbg hl1 hs1 hn1 ?_ hcc'
  rcases hant with h12 | h23 | h13
  · left; rcases hperm with ⟨hl, hs⟩ | ⟨hl, hs⟩
    exacts [hpair l s hls (by rwa [hl, hs]),
      hpair l s hls (by rwa [hl, hs, cyclicBetweenCount_comm])]
  · rcases hperm with ⟨_, hs⟩ | ⟨hl, _⟩
    · exact Or.inr (Or.inl (hlast_p hs_last (by rwa [hs])))
    · exact Or.inr (Or.inr (hlast_p hl_last (by rwa [hl])))
  · rcases hperm with ⟨hl, _⟩ | ⟨_, hs⟩
    · exact Or.inr (Or.inr (hlast_p hl_last (by rwa [hl])))
    · exact Or.inr (Or.inl (hlast_p hs_last (by rwa [hs])))

/-! ### Lemmas `lemma:one-side` and `lemma:two-sides` with `rmk:one-side` and `rmk:two-sides` -/

private lemma potentialQuadForm_sr_zero_normal_neg {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s l' s' : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hl' : l' = ⟨n - 2 - l.val, by have : l.val < s.val := hN.2.1; have := hN.2.2.1; omega⟩)
    (hs' : s' = ⟨n - 2 - s.val, by have := hN.2.2.1; omega⟩)
    (hl'_ne : l ≠ l') (hs'_ne : s ≠ s')
    (hcross : 2 * (1 - m l) * (1 - m s) * (potentialMatrix α θ l s +
      potentialMatrix α θ l' s' - potentialMatrix α θ l s' - potentialMatrix α θ l' s) < 0) :
    False := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, hs1, _, hcc⟩; subst hl'; subst hs'
  have hl_lt : l.val < s.val := hls; have hθ := (isCenteredCocircularCC_iff.mp hcc).1
  have hquad := potentialQuadForm_fourPoint α θ l ⟨n - 2 - l.val, by omega⟩
    s ⟨n - 2 - s.val, by omega⟩ (1 - m l) (1 - m s)
    (dihedralMass (DihedralGroup.sr (0 : ZMod n)) m - m)
    (dihedralMass_sr_zero_sub_self_normal (by omega) m hls hsn hbg)
  have hH {p q : Fin n} (hpq : p ≠ q) : 0 < potentialMatrix α θ p q := by
    rw [potentialMatrix_of_ne α θ hpq]
    exact Real.rpow_pos_of_pos (hθ.isCollisionFree.norm_sub_pos hpq) _
  have h1 : -2 * (1 - m l) ^ 2 * potentialMatrix α θ l ⟨n - 2 - l.val, by omega⟩ < 0 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hl1.symm); have := hH hl'_ne; nlinarith
  have h2 : -2 * (1 - m s) ^ 2 * potentialMatrix α θ s ⟨n - 2 - s.val, by omega⟩ < 0 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.symm); have := hH hs'_ne; nlinarith
  exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm _ (by rw [hquad]; linarith) hcc

private lemma normal_half_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ}
    {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ) :
    (l.val : ℝ) + 1 - (n : ℝ) / 2 ≠ 0 ∧ (s.val : ℝ) + 1 - (n : ℝ) / 2 ≠ 0 :=
  ⟨fun h ↦ not_normal_of_half_l hα hN (by exact_mod_cast
      (show ((2 * (l.val + 1) : ℕ) : ℝ) = n by push_cast; linarith)),
   fun h ↦ not_normal_of_half_s hα hN (by exact_mod_cast
      (show ((2 * (s.val + 1) : ℕ) : ℝ) = n by push_cast; linarith))⟩

private lemma threeSpecial_one_side_lt_half {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hm_opp : (m l - 1) * (m s - 1) < 0) (hs_half : 2 * (s.val + 1) < n) : False := by
  have hls := hN.2.1; have hsn := hN.2.2.1; have hl_lt : l.val < s.val := hls
  have hθ := (isCenteredCocircularCC_iff.mp hN.2.2.2.2.2.2.2).1; let _ : NeZero n := ⟨by omega⟩
  let s' : Fin n := ⟨n - 2 - s.val, by omega⟩; let l' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hss' : s < s' := by change s.val < n - 2 - s.val; omega
  have hs'l' : s' < l' := by change n - 2 - s.val < n - 2 - l.val; omega
  have hkq := keyquadri_potentialMatrix_rotated hα hθ hls hss' hs'l'
  have hcross_eq : 2 * (1 - m l) * (1 - m s) * (potentialMatrix α θ l s +
      potentialMatrix α θ l' s' - potentialMatrix α θ l s' - potentialMatrix α θ l' s) =
      -(2 * (1 - m l) * (1 - m s)) * (potentialMatrix α θ l s' + potentialMatrix α θ s l' -
        (potentialMatrix α θ l s + potentialMatrix α θ s' l')) := by
    rw [potentialMatrix_symm α θ l' s, potentialMatrix_symm α θ s' l']; ring
  exact potentialQuadForm_sr_zero_normal_neg hα hN rfl rfl (hls.trans (hss'.trans hs'l')).ne hss'.ne
    (by rw [hcross_eq]; exact mul_neg_of_pos_of_neg (by linarith) hkq)

private lemma rot_l_coord_casts {n : ℕ} {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n) :
    ((s.val - l.val - 1 : ℕ) : ℝ) + 1 = (s.val : ℝ) + 1 - ((l.val : ℝ) + 1) ∧
      ((n - 2 - l.val : ℕ) : ℝ) + 1 = (n : ℝ) - ((l.val : ℝ) + 1) := by
  have hl_lt : l.val < s.val := hls
  exact ⟨by rw [Nat.cast_sub (by omega), Nat.cast_sub hl_lt.le]; ring,
    by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring⟩

private lemma rot_s_coord_casts {n : ℕ} {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n) :
    ((n - 2 - s.val : ℕ) : ℝ) + 1 = (n : ℝ) - ((s.val : ℝ) + 1) ∧
      ((l.val + n - s.val - 1 : ℕ) : ℝ) + 1 = (l.val : ℝ) + 1 + (n : ℝ) - ((s.val : ℝ) + 1) := by
  have hl_lt : l.val < s.val := hls
  exact ⟨by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring,
    by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; ring⟩

/-- **Lemma `lemma:one-side`**: under the canonical `(l, s, n - 1)` normal form, if
`(m l - 1) * (m s - 1) < 0`, then `(l₁ - n / 2) * (s₁ - n / 2) < 0`. -/
theorem threeSpecial_one_side {n : ℕ} (_hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ) (hm_opp : (m l - 1) * (m s - 1) < 0) :
    ((l.val : ℝ) + 1 - (n : ℝ) / 2) * ((s.val : ℝ) + 1 - (n : ℝ) / 2) < 0 := by
  let hN : IsNormalSpecial α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  by_contra hge; push Not at hge; obtain ⟨hl_ne, hs_ne⟩ := normal_half_ne_zero hα hN
  have hpos := lt_of_le_of_ne hge (mul_ne_zero hl_ne hs_ne).symm
  have hl_lt_s : (l.val : ℝ) + 1 < (s.val : ℝ) + 1 := by
    have : l.val < s.val := hls; exact_mod_cast Nat.add_lt_add_right this 1
  rcases mul_pos_iff.mp hpos with ⟨hl_p, _⟩ | ⟨_, hs_n⟩
  · let _ : NeZero n := ⟨by omega⟩; obtain ⟨hN', hml', hms', _⟩ := normal_sr_zero_props hN
    have hnat : n < 2 * (l.val + 1) := by
      exact_mod_cast (show (n : ℝ) < 2 * ((l.val : ℝ) + 1) by linarith)
    exact threeSpecial_one_side_lt_half hα hN'
      (by rw [hml', hms', mul_comm]; exact hm_opp) (by dsimp; omega)
  · exact threeSpecial_one_side_lt_half hα hN hm_opp
      (by exact_mod_cast (show 2 * ((s.val : ℝ) + 1) < (n : ℝ) by linarith))

/-- **Remark `rmk:one-side` (item 1)**: rotating `l` to the last body gives
`(m s - 1) * (m (n - 1) - 1) < 0 → (s₁ - l₁ - n / 2) * (n - l₁ - n / 2) < 0`. -/
theorem threeSpecial_one_side_rot_l {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (hm_opp : (m s - 1) * (m ⟨n - 1, by omega⟩ - 1) < 0) :
    ((s.val : ℝ) + 1 - ((l.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((l.val : ℝ) + 1) - (n : ℝ) / 2) < 0 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨⟨hm', hl's', hs'n, hbg', hl'1, hs'1, hn'1, hcc'⟩, hml', hms', _⟩ :=
    normal_rot_l_props (⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩ : IsNormalSpecial α m l s θ)
  have h1 := threeSpecial_one_side hn hα hm' hl's' hs'n hbg' hl'1 hs'1 hn'1 hcc'
    (by rw [hml', hms']; exact hm_opp)
  obtain ⟨hc1, hc2⟩ := rot_l_coord_casts hls hsn; simpa [hc1, hc2] using h1

/-- **Remark `rmk:one-side` (item 2)**: rotating `s` to the last body gives
`(m l - 1) * (m (n - 1) - 1) < 0 → (l₁ + n - s₁ - n / 2) * (n - s₁ - n / 2) < 0`. -/
theorem threeSpecial_one_side_rot_s {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (hm_opp : (m l - 1) * (m ⟨n - 1, by omega⟩ - 1) < 0) :
    ((l.val : ℝ) + 1 + (n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) < 0 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨⟨hm', hl's', hs'n, hbg', hl'1, hs'1, hn'1, hcc'⟩, hml', hms', _⟩ :=
    normal_rot_s_props (⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩ : IsNormalSpecial α m l s θ)
  have h1 := threeSpecial_one_side hn hα hm' hl's' hs'n hbg' hl'1 hs'1 hn'1 hcc'
    (by rw [hml', hms', mul_comm]; exact hm_opp)
  obtain ⟨hc1, hc2⟩ := rot_s_coord_casts hls hsn; rw [hc1, hc2, mul_comm] at h1; exact h1

private lemma threeSpecial_two_sides_sum_lt {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hm_same : 0 < (m l - 1) * (m s - 1))
    (hs_gt_half : n < 2 * (s.val + 1)) (hsum_lt : (l.val + 1) + (s.val + 1) < n) : False := by
  have hls := hN.2.1; have hsn := hN.2.2.1; have hl_lt : l.val < s.val := hls
  have hθ := (isCenteredCocircularCC_iff.mp hN.2.2.2.2.2.2.2).1; let _ : NeZero n := ⟨by omega⟩
  let s' : Fin n := ⟨n - 2 - s.val, by omega⟩; let l' : Fin n := ⟨n - 2 - l.val, by omega⟩
  have hls' : l < s' := by change l.val < n - 2 - s.val; omega
  have hs's : s' < s := by change n - 2 - s.val < s.val; omega
  have hsl' : s < l' := by change s.val < n - 2 - l.val; omega
  have hkq := keyquadri_potentialMatrix_rotated hα hθ hls' hs's hsl'
  have hcross_eq : 2 * (1 - m l) * (1 - m s) * (potentialMatrix α θ l s +
      potentialMatrix α θ l' s' - potentialMatrix α θ l s' - potentialMatrix α θ l' s) =
      2 * (1 - m l) * (1 - m s) * (potentialMatrix α θ l s + potentialMatrix α θ s' l' -
        (potentialMatrix α θ l s' + potentialMatrix α θ s l')) := by
    rw [potentialMatrix_symm α θ s' l', potentialMatrix_symm α θ s l']; ring
  exact potentialQuadForm_sr_zero_normal_neg hα hN rfl rfl (hls.trans hsl').ne hs's.ne'
    (by rw [hcross_eq]; exact mul_neg_of_pos_of_neg (by linarith) hkq)

/-- **Lemma `lemma:two-sides`**: under the canonical `(l, s, n - 1)` normal form with
non-symmetric ordering, if `0 < (m l - 1) * (m s - 1)`, then `0 < (l₁ - n / 2) * (s₁ - n / 2)`. -/
theorem threeSpecial_two_sides {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ) (hm_same : 0 < (m l - 1) * (m s - 1)) :
    0 < ((l.val : ℝ) + 1 - (n : ℝ) / 2) * ((s.val : ℝ) + 1 - (n : ℝ) / 2) := by
  let hN : IsNormalSpecial α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  by_contra hle; push Not at hle; obtain ⟨hl_ne, hs_ne⟩ := normal_half_ne_zero hα hN
  have hneg := lt_of_le_of_ne hle (mul_ne_zero hl_ne hs_ne)
  have hl_lt_s : (l.val : ℝ) + 1 < (s.val : ℝ) + 1 := by
    have : l.val < s.val := hls; exact_mod_cast Nat.add_lt_add_right this 1
  have hs_gt_half : n < 2 * (s.val + 1) := by
    have : 0 < (s.val : ℝ) + 1 - (n : ℝ) / 2 := by nlinarith
    exact_mod_cast (show (n : ℝ) < 2 * ((s.val : ℝ) + 1) by linarith)
  rcases lt_trichotomy ((l.val + 1) + (s.val + 1)) n with hsum_lt | hsum_eq | hsum_gt
  · exact threeSpecial_two_sides_sum_lt hα hN hm_same hs_gt_half hsum_lt
  · have hm_ne : m l ≠ m s := fun he ↦
      hns ((threeBodiesOrderedSymmetrically_normal_iff hn m hls hsn).mpr (Or.inl ⟨he, hsum_eq⟩))
    let _ : NeZero n := ⟨by omega⟩; have hθ := (isCenteredCocircularCC_iff.mp hcc).1
    have hl_lt : l.val < s.val := hls
    have hx : ∀ i : Fin n, (dihedralMass (DihedralGroup.sr (0 : ZMod n)) m - m) i =
        (if i = l then m s - m l else 0) - (if i = s then m s - m l else 0) := fun i ↦ by
      rw [dihedralMass_sr_zero_sub_self_normal hn m hls hsn hbg,
        show (⟨n - 2 - l.val, by omega⟩ : Fin n) = s from Fin.ext (by dsimp; omega),
        show (⟨n - 2 - s.val, by omega⟩ : Fin n) = l from Fin.ext (by dsimp; omega)]
      rcases eq_or_ne i l with rfl | hil <;> rcases eq_or_ne i s with rfl | his
      exacts [absurd rfl hls.ne, by simp [hls.ne], by simp [hls.ne.symm], by simp [hil, his]]
    exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm _
      (potentialQuadForm_pair_neg hθ (sub_ne_zero.mpr hm_ne.symm) hls.ne _ hx) hcc
  · let _ : NeZero n := ⟨by omega⟩; obtain ⟨hN', hml', hms', _⟩ := normal_sr_zero_props hN
    have hl_lt_half : (l.val : ℝ) + 1 - (n : ℝ) / 2 < 0 := by nlinarith
    have hl_nat : 2 * (l.val + 1) < n := by
      exact_mod_cast (show 2 * ((l.val : ℝ) + 1) < (n : ℝ) by linarith)
    exact threeSpecial_two_sides_sum_lt hα hN' (by rw [hml', hms', mul_comm]; exact hm_same)
      (by dsimp; omega) (by dsimp; omega)

/-- **Remark `rmk:two-sides` (item 1)**: rotating `l` to the last body gives
`0 < (m s - 1) * (m (n - 1) - 1) → 0 < (s₁ - l₁ - n / 2) * (n - l₁ - n / 2)`. -/
theorem threeSpecial_two_sides_rot_l {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (hm_same : 0 < (m s - 1) * (m ⟨n - 1, by omega⟩ - 1)) :
    0 < ((s.val : ℝ) + 1 - ((l.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((l.val : ℝ) + 1) - (n : ℝ) / 2) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨⟨hm', hl's', hs'n, hbg', hl'1, hs'1, hn'1, hcc'⟩, hml', hms', hns'⟩ :=
    normal_rot_l_props (⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩ : IsNormalSpecial α m l s θ)
  have h1 := threeSpecial_two_sides hn hα hm' hl's' hs'n hbg' hl'1 hs'1 hn'1 (hns' hns) hcc'
    (by rw [hml', hms']; exact hm_same)
  obtain ⟨hc1, hc2⟩ := rot_l_coord_casts hls hsn; simpa [hc1, hc2] using h1

/-- **Remark `rmk:two-sides` (item 2)**: rotating `s` to the last body gives
`0 < (m l - 1) * (m (n - 1) - 1) → 0 < (l₁ + n - s₁ - n / 2) * (n - s₁ - n / 2)`. -/
theorem threeSpecial_two_sides_rot_s {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (hm_same : 0 < (m l - 1) * (m ⟨n - 1, by omega⟩ - 1)) :
    0 < ((l.val : ℝ) + 1 + (n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨⟨hm', hl's', hs'n, hbg', hl'1, hs'1, hn'1, hcc'⟩, hml', hms', hns'⟩ :=
    normal_rot_s_props (⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩ : IsNormalSpecial α m l s θ)
  have h1 := threeSpecial_two_sides hn hα hm' hl's' hs'n hbg' hl'1 hs'1 hn'1 (hns' hns) hcc'
    (by rw [hml', hms', mul_comm]; exact hm_same)
  obtain ⟨hc1, hc2⟩ := rot_s_coord_casts hls hsn; rw [hc1, hc2, mul_comm] at h1; exact h1

/-! ### Proposition `prp:two-equal-masses`: two equal special masses -/

private lemma not_normal_of_equal_ls_half {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s
      ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt) one_pos⟩)
    (hmls : m l = m s) (hs_lt_half : (s.val : ℝ) + 1 < (n : ℝ) / 2) : False := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  have hl_lt : l.val < s.val := hls; have hn3 : 3 ≤ n := by omega
  have hl_pos : (0 : ℝ) < (l.val : ℝ) + 1 := by positivity
  have hl_lt_s : (l.val : ℝ) + 1 < (s.val : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hl_lt 1
  have h1 : 0 < ((l.val : ℝ) + 1 + (n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((s.val : ℝ) + 1) - (n : ℝ) / 2) := mul_pos (by linarith) (by linarith)
  have hmln_ge : 0 ≤ (m l - 1) * (m ⟨n - 1, by omega⟩ - 1) := by
    by_contra hlt; push Not at hlt
    linarith [threeSpecial_one_side_rot_s hn3 hα hm hls hsn hbg hl1 hs1 hn1 hcc hlt]
  have hmln_pos : 0 < (m l - 1) * (m ⟨n - 1, by omega⟩ - 1) :=
    lt_of_le_of_ne hmln_ge (mul_ne_zero (sub_ne_zero.mpr hl1) (sub_ne_zero.mpr hn1)).symm
  have h2 : ((s.val : ℝ) + 1 - ((l.val : ℝ) + 1) - (n : ℝ) / 2) *
      ((n : ℝ) - ((l.val : ℝ) + 1) - (n : ℝ) / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hmsn_le : (m s - 1) * (m ⟨n - 1, by omega⟩ - 1) ≤ 0 := by
    by_contra hgt; push Not at hgt
    linarith [threeSpecial_two_sides_rot_l hn3 hα hm hls hsn hbg hl1 hs1 hn1 hns hcc hgt]
  rw [← hmls] at hmsn_le; linarith

private lemma not_normal_of_equal_ls {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} {l s : Fin n} {θ : Fin n → ℝ} (hN : IsNormalSpecial α m l s θ)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s
      ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt) one_pos⟩)
    (hmls : m l = m s) : False := by
  rcases hN with ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  have hl_lt : l.val < s.val := hls; have hn3 : 3 ≤ n := by omega
  have hm_same : 0 < (m l - 1) * (m s - 1) := by
    rw [← hmls, ← sq]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hl1)
  have hpos := threeSpecial_two_sides hn3 hα hm hls hsn hbg hl1 hs1 hn1 hns hcc hm_same
  let hN' : IsNormalSpecial α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  rcases mul_pos_iff.mp hpos with ⟨hl_gt, _⟩ | ⟨_, hs_lt⟩
  · let _ : NeZero n := ⟨by omega⟩; obtain ⟨hN'', hml', hms', hns'⟩ := normal_sr_zero_props hN'
    have hs'_lt_half : ((⟨n - 2 - l.val, by omega⟩ : Fin n).val : ℝ) + 1 < (n : ℝ) / 2 := by
      dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; linarith
    exact not_normal_of_equal_ls_half hα hN'' (hns' hns) (by rw [hml', hms', hmls]) hs'_lt_half
  · exact not_normal_of_equal_ls_half hα hN' hns hmls (by linarith)

/-- **Normalized `prp:two-equal-masses`**: in canonical `(l, s, n - 1)` normal form with
non-symmetric ordering, if two of the three special masses are equal, then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_threeSpecial_normal_of_two_equal {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {l s : Fin n} (hls : l < s) (hsn : s.val + 1 < n)
    (hbg : ∀ k, k ≠ l → k ≠ s → k ≠ ⟨n - 1, by omega⟩ → m k = 1)
    (hl1 : m l ≠ 1) (hs1 : m s ≠ 1) (hn1 : m ⟨n - 1, by omega⟩ ≠ 1)
    (hns : ¬ ThreeBodiesOrderedSymmetrically m l s ⟨n - 1, by omega⟩)
    (heq : m l = m s ∨ m s = m ⟨n - 1, by omega⟩ ∨ m l = m ⟨n - 1, by omega⟩)
    {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc; let _ : NeZero n := ⟨by omega⟩
  let hN : IsNormalSpecial α m l s θ := ⟨hm, hls, hsn, hbg, hl1, hs1, hn1, hcc⟩
  rcases heq with hmls | hmsn | hmln
  · exact not_normal_of_equal_ls hα hN hns hmls
  · obtain ⟨hN', hml', hms', hns'⟩ := normal_rot_l_props hN
    exact not_normal_of_equal_ls hα hN' (hns' hns) (by rw [hml', hms', hmsn])
  · obtain ⟨hN', hml', hms', hns'⟩ := normal_rot_s_props hN
    exact not_normal_of_equal_ls hα hN' (hns' hns) (by rw [hml', hms', hmln])

/-- **Proposition `prp:two-equal-masses`**: if `m` has three special masses with witness
`(c, i₁, i₂, i₃)`, they are not ordered symmetrically, and two of the special masses are equal,
then `(m, θ) ∉ 𝒞𝒞₀`. -/
theorem not_isCenteredCocircularCC_of_threeSpecial_two_equal {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {c : ℝ} {i₁ i₂ i₃ : Fin n} (hdist : i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃)
    (hne : m i₁ ≠ c ∧ m i₂ ≠ c ∧ m i₃ ≠ c)
    (heq_bg : ∀ k, k ≠ i₁ → k ≠ i₂ → k ≠ i₃ → m k = c)
    (hns : ¬ IsThreeSpecialMassesOrderedSymmetrically m)
    (heq_pair : m i₁ = m i₂ ∨ m i₂ = m i₃ ∨ m i₁ = m i₃) {θ : Fin n → ℝ} :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  have hn : 3 ≤ n := by
    have hle := Finset.card_le_univ ({i₁, i₂, i₃} : Finset (Fin n))
    rw [card_triple_eq_three hdist, Fintype.card_fin] at hle; exact hle
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨r, a, l, s, _, ⟨hm', hls, hsn, hbg, hl1, hs1, hn1, hcc'⟩, hns', hlast, hperm⟩ :=
    exists_threeSpecial_normal_form_of_witness hn hm hdist hne heq_bg hcc
  let d : Fin n := ⟨a.val, ZMod.val_lt a⟩
  have hm_app (k : Fin n) : (r • dihedralMass (DihedralGroup.r a) m) k = r * m (k + d) := by
    simp [d, Pi.smul_apply, smul_eq_mul, dihedralMass_r_apply]
  refine not_isCenteredCocircularCC_threeSpecial_normal_of_two_equal hn hα hm' hls hsn
    hbg hl1 hs1 hn1 (hns' hns) ?_ hcc'
  rw [hm_app l, hm_app s, hm_app ⟨n - 1, by omega⟩, hlast]
  rcases hperm with ⟨hl, hs⟩ | ⟨hl, hs⟩ <;> rw [hl, hs]
  · rcases heq_pair with h | h | h
    exacts [Or.inl (congrArg (r * ·) h), Or.inr (Or.inl (congrArg (r * ·) h)),
      Or.inr (Or.inr (congrArg (r * ·) h))]
  · rcases heq_pair with h | h | h
    exacts [Or.inl (congrArg (r * ·) h.symm), Or.inr (Or.inr (congrArg (r * ·) h)),
      Or.inr (Or.inl (congrArg (r * ·) h))]

end Papers.arxiv_2407_04702
