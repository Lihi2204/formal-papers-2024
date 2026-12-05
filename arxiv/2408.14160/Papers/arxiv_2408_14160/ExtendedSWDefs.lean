module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import PaperLib.Algebra.Virasoro.HalfDerivations

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Extended Schrödinger-Witt Algebra $\widetilde{\mathfrak{so}}$

Constructs the extended Schrödinger-Witt Lie algebra `ExtendedSW K` ($\widetilde{\mathfrak{so}}$)
over any commutative `ℚ`-algebra `K`:

1. **Carrier and linear structure (`L391-399`)**: four `ℤ →₀ K` mode components `modeL`, `modeM`,
   `modeN`, `modeY` with basis generators `swL`, `swM`, `swN`, `swY`, decomposition
   `eq_sum_generators`, and `linearMap_ext`.
2. **Lie structure**: `Bracket`, `LieRing`, and `LieAlgebra K` instances satisfying all relations
   of `main.tex:394-396`.
3. **Grading and finite generation**: scaled `ℤ`-grading `swGrading K` (`GradedLieAlgebra`),
   explicit finite generating set `lieSpan_sw_eq_top`, and nonabelianity `sw_nonabelian`.

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Definition at lines 391–399).

## Formalization Notes

None for `ExtendedSW K`.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

section Helpers

variable {K : Type*} [CommRing K]

private noncomputable def swBilFinsupp (f g : ℤ →₀ K)
    (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) : ℤ →₀ K :=
  f.sum fun m a ↦ g.sum fun n b ↦ Finsupp.single (idx m n) (coeff m n * a * b)

private lemma swBilFinsupp_zero_left (g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    swBilFinsupp 0 g idx coeff = 0 := by simp [swBilFinsupp]

private lemma swBilFinsupp_zero_right (f : ℤ →₀ K) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    swBilFinsupp f 0 idx coeff = 0 := by simp [swBilFinsupp]

private lemma swBilFinsupp_add_left (f₁ f₂ g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) : swBilFinsupp (f₁ + f₂) g idx coeff =
      swBilFinsupp f₁ g idx coeff + swBilFinsupp f₂ g idx coeff := by
  rw [swBilFinsupp, swBilFinsupp, swBilFinsupp]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n _ ↦ by rw [← Finsupp.single_add]; congr 1; ring

private lemma swBilFinsupp_add_right (f g₁ g₂ : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) : swBilFinsupp f (g₁ + g₂) idx coeff =
      swBilFinsupp f g₁ idx coeff + swBilFinsupp f g₂ idx coeff := by
  rw [swBilFinsupp, swBilFinsupp, swBilFinsupp, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun n b₁ b₂ ↦ ?_
  rw [← Finsupp.single_add]; congr 1; ring

private lemma swBilFinsupp_smul_left (r : K) (f g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) :
    swBilFinsupp (r • f) g idx coeff = r • swBilFinsupp f g idx coeff := by
  rw [swBilFinsupp, swBilFinsupp, Finsupp.sum_smul_index' (g := f) (fun _ ↦ by simp),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_; rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma swBilFinsupp_smul_right (r : K) (f g : ℤ →₀ K) (idx : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → K) :
    swBilFinsupp f (r • g) idx coeff = r • swBilFinsupp f g idx coeff := by
  rw [swBilFinsupp, swBilFinsupp, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := g) (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun n _ ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma swBilFinsupp_single (m n : ℤ) (idx : ℤ → ℤ → ℤ) (coeff : ℤ → ℤ → K) :
    swBilFinsupp (Finsupp.single m (1 : K)) (Finsupp.single n 1) idx coeff =
      Finsupp.single (idx m n) (coeff m n) := by
  rw [swBilFinsupp, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), mul_one, mul_one]

private lemma swBilFinsupp_apply_eq_zero {f g : ℤ →₀ K} {idx : ℤ → ℤ → ℤ}
    {coeff : ℤ → ℤ → K} {k : ℤ} (h : ∀ m ∈ f.support, ∀ n ∈ g.support, idx m n ≠ k) :
    (swBilFinsupp f g idx coeff) k = 0 := by
  rw [swBilFinsupp, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun n hn ↦ Finsupp.single_eq_of_ne (h m hm n hn).symm

private noncomputable def swLofElem {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r : K) : ⨁ k : G, ℒ k :=
  DirectSum.lof K G (fun k ↦ ℒ k) g ⟨r • v, (ℒ g).smul_mem r hv⟩

private lemma swLofElem_zero {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) :
    swLofElem ℒ g v hv (0 : K) = 0 := by
  have hz : (⟨(0 : K) • v, (ℒ g).smul_mem 0 hv⟩ : ℒ g) = 0 := Subtype.ext (zero_smul K v)
  rw [swLofElem, hz, map_zero]

private lemma swLofElem_add {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r s : K) :
    swLofElem ℒ g v hv (r + s) = swLofElem ℒ g v hv r + swLofElem ℒ g v hv s := by
  dsimp only [swLofElem]; rw [← map_add]; congr 1; exact Subtype.ext (add_smul r s v)

private lemma swLofElem_mul {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) (r s : K) :
    swLofElem ℒ g v hv (r * s) = r • swLofElem ℒ g v hv s := by
  dsimp only [swLofElem]; rw [← map_smul]; congr 1; exact Subtype.ext (mul_smul r s v)

private lemma swLofElem_one {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (g : G) (v : L) (hv : v ∈ ℒ g) :
    swLofElem ℒ g v hv 1 = DirectSum.lof K G (fun k ↦ ℒ k) g ⟨v, hv⟩ := by
  dsimp only [swLofElem]; congr 1; exact Subtype.ext (one_smul K v)

private lemma sw_finsupp_sum_lofElem_add {G L : Type*} [AddCommGroup L] [Module K L]
    [DecidableEq G] (ℒ : G → Submodule K L) (deg : ℤ → G) (v : ℤ → L)
    (hv : ∀ n, v n ∈ ℒ (deg n)) (f₁ f₂ : ℤ →₀ K) :
    (f₁ + f₂).sum (fun n r ↦ swLofElem ℒ (deg n) (v n) (hv n) r) =
      f₁.sum (fun n r ↦ swLofElem ℒ (deg n) (v n) (hv n) r) +
        f₂.sum (fun n r ↦ swLofElem ℒ (deg n) (v n) (hv n) r) :=
  Finsupp.sum_add_index' (fun n ↦ swLofElem_zero ℒ (deg n) (v n) (hv n))
    (fun n r s ↦ swLofElem_add ℒ (deg n) (v n) (hv n) r s)

private lemma sw_finsupp_sum_lofElem_smul {G L : Type*} [AddCommGroup L] [Module K L]
    [DecidableEq G] (ℒ : G → Submodule K L) (deg : ℤ → G) (v : ℤ → L)
    (hv : ∀ n, v n ∈ ℒ (deg n)) (r : K) (f : ℤ →₀ K) :
    (r • f).sum (fun n s ↦ swLofElem ℒ (deg n) (v n) (hv n) s) =
      r • f.sum (fun n s ↦ swLofElem ℒ (deg n) (v n) (hv n) s) := by
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index' (g := f)
    (fun n ↦ swLofElem_zero ℒ (deg n) (v n) (hv n))).trans ?_
  refine Finsupp.sum_congr fun n _ ↦ ?_
  simpa only [smul_eq_mul] using swLofElem_mul ℒ (deg n) (v n) (hv n) r (f n)

private lemma sw_sum_single_lofElem {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (deg : ℤ → G) (v : ℤ → L) (hv : ∀ n, v n ∈ ℒ (deg n)) (n : ℤ) :
    (Finsupp.single n (1 : K)).sum (fun m r ↦ swLofElem ℒ (deg m) (v m) (hv m) r) =
      DirectSum.lof K G (fun k ↦ ℒ k) (deg n) ⟨v n, hv n⟩ := by
  rw [Finsupp.sum_single_index (swLofElem_zero _ _ _ _), swLofElem_one]

private lemma sw_coeAddMonoidHom_apply {G L : Type*} [AddCommGroup L] [Module K L] [DecidableEq G]
    (ℒ : G → Submodule K L) (y : ⨁ k : G, ℒ k) :
    DirectSum.coeAddMonoidHom ℒ y = DirectSum.coeLinearMap ℒ y := rfl

private lemma sw_inv_rat_smul_int_smul {M : Type*} [Algebra ℚ K] [AddCommGroup M] [Module K M]
    {a : ℤ} (ha : a ≠ 0) (v : M) : algebraMap ℚ K ((a : ℚ)⁻¹) • ((a : K) • v) = v := by
  rw [smul_smul, ← map_intCast (algebraMap ℚ K) a, ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr ha), map_one, one_smul]

private lemma sw_support_eq_of_forall {ι : Type*} {P : ι → Prop} {f : ι →₀ K}
    (hf : ∀ m, ¬P m → f m = 0) : ∀ m ∈ f.support, P m := fun m hm ↦
  by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hf m h)

end Helpers

/-! ### 1. Extended Schrödinger-Witt algebra `ExtendedSW K` -/

/-- The extended Schrödinger-Witt Lie algebra $\widetilde{\mathfrak{so}}$ over `K`, realized
with four `ℤ →₀ K` mode components for `{L_n, M_n, N_n, Y_{n+1/2} | n ∈ ℤ}`. -/
@[ext]
structure ExtendedSW (K : Type*) [CommRing K] where
  /-- Coefficient function on the Virasoro-type modes `L_n` (`n ∈ ℤ`). -/
  modeL : ℤ →₀ K
  /-- Coefficient function on the modes `M_n` (`n ∈ ℤ`). -/
  modeM : ℤ →₀ K
  /-- Coefficient function on the modes `N_n` (`n ∈ ℤ`). -/
  modeN : ℤ →₀ K
  /-- Coefficient function on the half-integer modes `Y_{n+1/2}` (`n ∈ ℤ`). -/
  modeY : ℤ →₀ K

namespace ExtendedSW

section LinearStructure

variable {K : Type*} [CommRing K]

/-- Componentwise additive commutative group structure on `ExtendedSW K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ExtendedSW K) where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.modeL + y.modeL, x.modeM + y.modeM, x.modeN + y.modeN, x.modeY + y.modeY⟩
  neg x := ⟨-x.modeL, -x.modeM, -x.modeN, -x.modeY⟩
  sub x y := ⟨x.modeL - y.modeL, x.modeM - y.modeM, x.modeN - y.modeN, x.modeY - y.modeY⟩
  nsmul n x := ⟨n • x.modeL, n • x.modeM, n • x.modeN, n • x.modeY⟩
  zsmul z x := ⟨z • x.modeL, z • x.modeM, z • x.modeN, z • x.modeY⟩
  add_assoc _ _ _ := ExtendedSW.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ExtendedSW.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ExtendedSW.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := ExtendedSW.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ExtendedSW.ext (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ExtendedSW.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ExtendedSW.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ExtendedSW.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ExtendedSW.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ExtendedSW.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ExtendedSW.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `ExtendedSW K`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (ExtendedSW K) := ⟨0⟩

/-- Componentwise `K`-module structure on `ExtendedSW K`. -/
noncomputable instance instModule : Module K (ExtendedSW K) where
  smul r x := ⟨r • x.modeL, r • x.modeM, r • x.modeN, r • x.modeY⟩
  one_smul _ := ExtendedSW.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ExtendedSW.ext (mul_smul _ _ _) (mul_smul _ _ _)
    (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ExtendedSW.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ExtendedSW.ext (smul_add _ _ _) (smul_add _ _ _)
    (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ExtendedSW.ext (add_smul _ _ _) (add_smul _ _ _)
    (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ExtendedSW.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

section
variable (x y : ExtendedSW K) (r : K) (n : ℕ) (z : ℤ)
@[simp, grind =] theorem zero_modeL : (0 : ExtendedSW K).modeL = 0 := by rfl
@[simp, grind =] theorem zero_modeM : (0 : ExtendedSW K).modeM = 0 := by rfl
@[simp, grind =] theorem zero_modeN : (0 : ExtendedSW K).modeN = 0 := by rfl
@[simp, grind =] theorem zero_modeY : (0 : ExtendedSW K).modeY = 0 := by rfl
@[simp, grind =] theorem add_modeL : (x + y).modeL = x.modeL + y.modeL := by rfl
@[simp, grind =] theorem add_modeM : (x + y).modeM = x.modeM + y.modeM := by rfl
@[simp, grind =] theorem add_modeN : (x + y).modeN = x.modeN + y.modeN := by rfl
@[simp, grind =] theorem add_modeY : (x + y).modeY = x.modeY + y.modeY := by rfl
@[simp, grind =] theorem neg_modeL : (-x).modeL = -x.modeL := by rfl
@[simp, grind =] theorem neg_modeM : (-x).modeM = -x.modeM := by rfl
@[simp, grind =] theorem neg_modeN : (-x).modeN = -x.modeN := by rfl
@[simp, grind =] theorem neg_modeY : (-x).modeY = -x.modeY := by rfl
@[simp, grind =] theorem sub_modeL : (x - y).modeL = x.modeL - y.modeL := by rfl
@[simp, grind =] theorem sub_modeM : (x - y).modeM = x.modeM - y.modeM := by rfl
@[simp, grind =] theorem sub_modeN : (x - y).modeN = x.modeN - y.modeN := by rfl
@[simp, grind =] theorem sub_modeY : (x - y).modeY = x.modeY - y.modeY := by rfl
@[simp, grind =] theorem smul_modeL : (r • x).modeL = r • x.modeL := by rfl
@[simp, grind =] theorem smul_modeM : (r • x).modeM = r • x.modeM := by rfl
@[simp, grind =] theorem smul_modeN : (r • x).modeN = r • x.modeN := by rfl
@[simp, grind =] theorem smul_modeY : (r • x).modeY = r • x.modeY := by rfl
@[simp, grind =] theorem nsmul_modeL : (n • x).modeL = n • x.modeL := by rfl
@[simp, grind =] theorem nsmul_modeM : (n • x).modeM = n • x.modeM := by rfl
@[simp, grind =] theorem nsmul_modeN : (n • x).modeN = n • x.modeN := by rfl
@[simp, grind =] theorem nsmul_modeY : (n • x).modeY = n • x.modeY := by rfl
@[simp, grind =] theorem zsmul_modeL : (z • x).modeL = z • x.modeL := by rfl
@[simp, grind =] theorem zsmul_modeM : (z • x).modeM = z • x.modeM := by rfl
@[simp, grind =] theorem zsmul_modeN : (z • x).modeN = z • x.modeN := by rfl
@[simp, grind =] theorem zsmul_modeY : (z • x).modeY = z • x.modeY := by rfl
end

end LinearStructure

section Generators

variable (K : Type*) [CommRing K]

/-- Basis generator `L_n` (`n ∈ ℤ`) of `ExtendedSW K`. -/
noncomputable def swL (n : ℤ) : ExtendedSW K := ⟨Finsupp.single n 1, 0, 0, 0⟩
theorem swL_def (n : ℤ) : swL K n = ⟨Finsupp.single n 1, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem swL_modeL (n : ℤ) : (swL K n).modeL = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem swL_modeM (n : ℤ) : (swL K n).modeM = 0 := by rfl
@[simp, grind =] theorem swL_modeN (n : ℤ) : (swL K n).modeN = 0 := by rfl
@[simp, grind =] theorem swL_modeY (n : ℤ) : (swL K n).modeY = 0 := by rfl

/-- Basis generator `M_n` (`n ∈ ℤ`) of `ExtendedSW K`. -/
noncomputable def swM (n : ℤ) : ExtendedSW K := ⟨0, Finsupp.single n 1, 0, 0⟩
theorem swM_def (n : ℤ) : swM K n = ⟨0, Finsupp.single n 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem swM_modeL (n : ℤ) : (swM K n).modeL = 0 := by rfl
@[simp, grind =] theorem swM_modeM (n : ℤ) : (swM K n).modeM = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem swM_modeN (n : ℤ) : (swM K n).modeN = 0 := by rfl
@[simp, grind =] theorem swM_modeY (n : ℤ) : (swM K n).modeY = 0 := by rfl

/-- Basis generator `N_n` (`n ∈ ℤ`) of `ExtendedSW K`. -/
noncomputable def swN (n : ℤ) : ExtendedSW K := ⟨0, 0, Finsupp.single n 1, 0⟩
theorem swN_def (n : ℤ) : swN K n = ⟨0, 0, Finsupp.single n 1, 0⟩ := by rfl
@[simp, grind =] theorem swN_modeL (n : ℤ) : (swN K n).modeL = 0 := by rfl
@[simp, grind =] theorem swN_modeM (n : ℤ) : (swN K n).modeM = 0 := by rfl
@[simp, grind =] theorem swN_modeN (n : ℤ) : (swN K n).modeN = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem swN_modeY (n : ℤ) : (swN K n).modeY = 0 := by rfl

/-- Basis generator `Y_{n+1/2}` (`n ∈ ℤ`) of `ExtendedSW K`. -/
noncomputable def swY (n : ℤ) : ExtendedSW K := ⟨0, 0, 0, Finsupp.single n 1⟩
theorem swY_def (n : ℤ) : swY K n = ⟨0, 0, 0, Finsupp.single n 1⟩ := by rfl
@[simp, grind =] theorem swY_modeL (n : ℤ) : (swY K n).modeL = 0 := by rfl
@[simp, grind =] theorem swY_modeM (n : ℤ) : (swY K n).modeM = 0 := by rfl
@[simp, grind =] theorem swY_modeN (n : ℤ) : (swY K n).modeN = 0 := by rfl
@[simp, grind =] theorem swY_modeY (n : ℤ) : (swY K n).modeY = Finsupp.single n 1 := by rfl

/-- `ExtendedSW K` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (ExtendedSW K) :=
  ⟨⟨swL K 0, 0, fun h ↦ one_ne_zero (α := K)
    (by simpa using congrArg (fun v : ExtendedSW K ↦ v.modeL 0) h)⟩⟩

variable {K}

private noncomputable def toProdEquiv :
    ExtendedSW K ≃ₗ[K] (ℤ →₀ K) × (ℤ →₀ K) × (ℤ →₀ K) × (ℤ →₀ K) where
  toFun x := (x.modeL, x.modeM, x.modeN, x.modeY)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma modeL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSW K) :
    (∑ i ∈ s, f i).modeL = ∑ i ∈ s, (f i).modeL :=
  map_sum ((LinearMap.fst K (ℤ →₀ K) _).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeM_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSW K) :
    (∑ i ∈ s, f i).modeM = ∑ i ∈ s, (f i).modeM :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _)).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeN_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSW K) :
    (∑ i ∈ s, f i).modeN = ∑ i ∈ s, (f i).modeN :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) _).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

private lemma modeY_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedSW K) :
    (∑ i ∈ s, f i).modeY = ∑ i ∈ s, (f i).modeY :=
  map_sum (((LinearMap.snd K (ℤ →₀ K) _).comp
    ((LinearMap.snd K (ℤ →₀ K) _).comp (LinearMap.snd K (ℤ →₀ K) _))).toAddMonoidHom.comp
    (toProdEquiv (K := K)).toAddMonoidHom) f s

/-- Decomposition of any element `x : ExtendedSW K` into a finite `K`-linear combination of
generators `swL`, `swM`, `swN`, `swY`. -/
theorem eq_sum_generators (x : ExtendedSW K) :
    x = x.modeL.sum (fun n r ↦ r • swL K n) + x.modeM.sum (fun n r ↦ r • swM K n) +
      x.modeN.sum (fun n r ↦ r • swN K n) + x.modeY.sum (fun n r ↦ r • swY K n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_
  · rw [add_modeL, add_modeL, add_modeL, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      modeL_finset_sum, modeL_finset_sum, modeL_finset_sum, modeL_finset_sum]
    simp only [smul_modeL, swM_modeL, swN_modeL, swY_modeL, smul_zero, Finset.sum_const_zero,
      add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeL, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeM, add_modeM, add_modeM, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      modeM_finset_sum, modeM_finset_sum, modeM_finset_sum, modeM_finset_sum]
    simp only [smul_modeM, swL_modeM, swN_modeM, swY_modeM, smul_zero, Finset.sum_const_zero,
      zero_add, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeM, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeN, add_modeN, add_modeN, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      modeN_finset_sum, modeN_finset_sum, modeN_finset_sum, modeN_finset_sum]
    simp only [smul_modeN, swL_modeN, swM_modeN, swY_modeN, smul_zero, Finset.sum_const_zero,
      zero_add, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.modeN, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]
  · rw [add_modeY, add_modeY, add_modeY, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      modeY_finset_sum, modeY_finset_sum, modeY_finset_sum, modeY_finset_sum]
    simp only [smul_modeY, swL_modeY, swM_modeY, swN_modeY, smul_zero, Finset.sum_const_zero,
      zero_add]
    conv_lhs => rw [← Finsupp.sum_single x.modeY, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.smul_single]

/-- Generator extensionality for `K`-linear maps out of `ExtendedSW K`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M] {f g : ExtendedSW K →ₗ[K] M}
    (hL : ∀ n : ℤ, f (swL K n) = g (swL K n)) (hM : ∀ n : ℤ, f (swM K n) = g (swM K n))
    (hN : ∀ n : ℤ, f (swN K n) = g (swN K n)) (hY : ∀ n : ℤ, f (swY K n) = g (swY K n)) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  conv_lhs => rw [eq_sum_generators x]
  conv_rhs => rw [eq_sum_generators x]
  simp only [Finsupp.sum, map_add, map_sum, map_smul, hL, hM, hN, hY]

end Generators

section LieStructure

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private noncomputable def swCoeffY (m n : ℤ) : K :=
  algebraMap ℚ K ((n : ℚ) + (1 - m) / 2)

/-- Lie bracket on `ExtendedSW K` over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instBracket : Bracket (ExtendedSW K) (ExtendedSW K) where
  bracket x y :=
    { modeL := x.modeL.sum fun m a ↦ y.modeL.sum fun n b ↦
        Finsupp.single (m + n) (((n : K) - m) * a * b)
      modeM :=
        (x.modeL.sum fun m a ↦ y.modeM.sum fun n b ↦ Finsupp.single (m + n) ((n : K) * a * b)) +
        (x.modeM.sum fun m a ↦ y.modeL.sum fun n b ↦
          Finsupp.single (m + n) (-(m : K) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeM.sum fun n b ↦ Finsupp.single (m + n) ((2 : K) * a * b)) +
        (x.modeM.sum fun m a ↦ y.modeN.sum fun n b ↦
          Finsupp.single (m + n) (-(2 : K) * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeY.sum fun n b ↦
          Finsupp.single (m + n + 1) (((m : K) - n) * a * b))
      modeN :=
        (x.modeL.sum fun m a ↦ y.modeN.sum fun n b ↦ Finsupp.single (m + n) ((n : K) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeL.sum fun n b ↦ Finsupp.single (m + n) (-(m : K) * a * b))
      modeY :=
        (x.modeL.sum fun m a ↦ y.modeY.sum fun n b ↦
          Finsupp.single (m + n) (algebraMap ℚ K ((n : ℚ) + (1 - m) / 2) * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeL.sum fun n b ↦
          Finsupp.single (m + n) (-algebraMap ℚ K ((m : ℚ) + (1 - n) / 2) * a * b)) +
        (x.modeN.sum fun m a ↦ y.modeY.sum fun n b ↦ Finsupp.single (m + n) (1 * a * b)) +
        (x.modeY.sum fun m a ↦ y.modeN.sum fun n b ↦ Finsupp.single (m + n) ((-1) * a * b)) }

private lemma lie_modeL_eq (x y : ExtendedSW K) :
    (⁅x, y⁆).modeL = swBilFinsupp x.modeL y.modeL (· + ·) (fun m n ↦ (n : K) - m) := by rfl

private lemma lie_modeM_eq (x y : ExtendedSW K) :
    (⁅x, y⁆).modeM =
      swBilFinsupp x.modeL y.modeM (· + ·) (fun _ n ↦ (n : K)) +
      swBilFinsupp x.modeM y.modeL (· + ·) (fun m _ ↦ -(m : K)) +
      swBilFinsupp x.modeN y.modeM (· + ·) (fun _ _ ↦ (2 : K)) +
      swBilFinsupp x.modeM y.modeN (· + ·) (fun _ _ ↦ -(2 : K)) +
      swBilFinsupp x.modeY y.modeY (fun m n ↦ m + n + 1) (fun m n ↦ (m : K) - n) := by rfl

private lemma lie_modeN_eq (x y : ExtendedSW K) :
    (⁅x, y⁆).modeN =
      swBilFinsupp x.modeL y.modeN (· + ·) (fun _ n ↦ (n : K)) +
      swBilFinsupp x.modeN y.modeL (· + ·) (fun m _ ↦ -(m : K)) := by rfl

private lemma lie_modeY_eq (x y : ExtendedSW K) :
    (⁅x, y⁆).modeY =
      swBilFinsupp x.modeL y.modeY (· + ·) (fun m n ↦ swCoeffY m n) +
      swBilFinsupp x.modeY y.modeL (· + ·) (fun m n ↦ -swCoeffY n m) +
      swBilFinsupp x.modeN y.modeY (· + ·) (fun _ _ ↦ 1) +
      swBilFinsupp x.modeY y.modeN (· + ·) (fun _ _ ↦ -1) := by rfl

private lemma sw_add_left (x y z : ExtendedSW K) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, add_modeL, add_modeM,
      add_modeN, add_modeY, swBilFinsupp_add_left] <;> abel

private lemma sw_add_right (x y z : ExtendedSW K) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, add_modeL, add_modeM,
      add_modeN, add_modeY, swBilFinsupp_add_right] <;> abel

private lemma sw_smul_left (r : K) (x y : ExtendedSW K) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, smul_modeL, smul_modeM,
      smul_modeN, smul_modeY, swBilFinsupp_smul_left, smul_add]

private lemma sw_smul_right (r : K) (x y : ExtendedSW K) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;>
    simp only [lie_modeL_eq, lie_modeM_eq, lie_modeN_eq, lie_modeY_eq, smul_modeL, smul_modeM,
      smul_modeN, smul_modeY, swBilFinsupp_smul_right, smul_add]

private lemma sw_neg_right (x y : ExtendedSW K) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  rw [← neg_one_smul K y, sw_smul_right, neg_one_smul]

private noncomputable def swAdLeft (x : ExtendedSW K) : ExtendedSW K →ₗ[K] ExtendedSW K where
  toFun y := ⁅x, y⁆; map_add' := sw_add_right x; map_smul' r y := sw_smul_right r x y

private noncomputable def swAdRight (y : ExtendedSW K) : ExtendedSW K →ₗ[K] ExtendedSW K where
  toFun x := ⁅x, y⁆; map_add' x₁ x₂ := sw_add_left x₁ x₂ y; map_smul' r x := sw_smul_left r x y

private lemma sw_zero_right (x : ExtendedSW K) : ⁅x, (0 : ExtendedSW K)⁆ = 0 :=
  (swAdLeft x).map_zero

attribute [local simp] lie_modeL_eq lie_modeM_eq lie_modeN_eq lie_modeY_eq
  swBilFinsupp_zero_left swBilFinsupp_zero_right swBilFinsupp_single swCoeffY

variable (K)

@[simp, grind =] theorem lie_swL_swL (m n : ℤ) :
    ⁅swL K m, swL K n⁆ = ((n : K) - m) • swL K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swL_swM (m n : ℤ) :
    ⁅swL K m, swM K n⁆ = (n : K) • swM K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swM_swL (m n : ℤ) :
    ⁅swM K m, swL K n⁆ = (-(m : K)) • swM K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swL_swN (m n : ℤ) :
    ⁅swL K m, swN K n⁆ = (n : K) • swN K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swN_swL (m n : ℤ) :
    ⁅swN K m, swL K n⁆ = (-(m : K)) • swN K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swN_swM (m n : ℤ) :
    ⁅swN K m, swM K n⁆ = (2 : K) • swM K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swM_swN (m n : ℤ) :
    ⁅swM K m, swN K n⁆ = (-(2 : K)) • swM K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swL_swY (m n : ℤ) :
    ⁅swL K m, swY K n⁆ = algebraMap ℚ K ((n : ℚ) + (1 - m) / 2) • swY K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swY_swL (m n : ℤ) :
    ⁅swY K m, swL K n⁆ = (-algebraMap ℚ K ((m : ℚ) + (1 - n) / 2)) • swY K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swN_swY (m n : ℤ) : ⁅swN K m, swY K n⁆ = swY K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swY_swN (m n : ℤ) : ⁅swY K m, swN K n⁆ = -swY K (m + n) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp [Finsupp.single_neg]

@[simp, grind =] theorem lie_swY_swY (m n : ℤ) :
    ⁅swY K m, swY K n⁆ = ((m : K) - n) • swM K (m + n + 1) := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swM_swM (m n : ℤ) : ⁅swM K m, swM K n⁆ = 0 := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swM_swY (m n : ℤ) : ⁅swM K m, swY K n⁆ = 0 := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swY_swM (m n : ℤ) : ⁅swY K m, swM K n⁆ = 0 := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

@[simp, grind =] theorem lie_swN_swN (m n : ℤ) : ⁅swN K m, swN K n⁆ = 0 := by
  refine ExtendedSW.ext ?_ ?_ ?_ ?_ <;> simp

variable {K}

private lemma sw_skew (x y : ExtendedSW K) : ⁅x, y⁆ = -⁅y, x⁆ := by
  suffices h : swAdRight y = -swAdLeft y from LinearMap.congr_fun h x
  refine linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
  · refine LinearMap.congr_fun (linearMap_ext (f := swAdLeft (swL K m)) (g := -swAdRight (swL K m))
      (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)) y
    · change ⁅swL K m, swL K n⁆ = -⁅swL K n, swL K m⁆
      simp [add_comm m n, ← neg_smul, neg_sub]
    · change ⁅swL K m, swM K n⁆ = -⁅swM K n, swL K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swL K m, swN K n⁆ = -⁅swN K n, swL K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swL K m, swY K n⁆ = -⁅swY K n, swL K m⁆
      simp [add_comm m n, ← neg_smul]
  · refine LinearMap.congr_fun (linearMap_ext (f := swAdLeft (swM K m)) (g := -swAdRight (swM K m))
      (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)) y
    · change ⁅swM K m, swL K n⁆ = -⁅swL K n, swM K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swM K m, swM K n⁆ = -⁅swM K n, swM K m⁆; simp
    · change ⁅swM K m, swN K n⁆ = -⁅swN K n, swM K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swM K m, swY K n⁆ = -⁅swY K n, swM K m⁆; simp
  · refine LinearMap.congr_fun (linearMap_ext (f := swAdLeft (swN K m)) (g := -swAdRight (swN K m))
      (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)) y
    · change ⁅swN K m, swL K n⁆ = -⁅swL K n, swN K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swN K m, swM K n⁆ = -⁅swM K n, swN K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swN K m, swN K n⁆ = -⁅swN K n, swN K m⁆; simp
    · change ⁅swN K m, swY K n⁆ = -⁅swY K n, swN K m⁆
      simp [add_comm m n]
  · refine LinearMap.congr_fun (linearMap_ext (f := swAdLeft (swY K m)) (g := -swAdRight (swY K m))
      (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)) y
    · change ⁅swY K m, swL K n⁆ = -⁅swL K n, swY K m⁆
      simp [add_comm m n, ← neg_smul]
    · change ⁅swY K m, swM K n⁆ = -⁅swM K n, swY K m⁆; simp
    · change ⁅swY K m, swN K n⁆ = -⁅swN K n, swY K m⁆
      simp [add_comm m n]
    · change ⁅swY K m, swY K n⁆ = -⁅swY K n, swY K m⁆
      simp [add_comm m n, ← neg_smul, neg_sub]

private lemma sw_self (x : ExtendedSW K) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : K) • ⁅x, x⁆ = 0 := by
    rw [two_smul]; conv_rhs => rw [← add_neg_cancel ⁅x, x⁆]
    exact congrArg (⁅x, x⁆ + ·) (sw_skew x x)
  have h2ne : (2 : K) * algebraMap ℚ K (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num
  rw [← one_smul K ⁅x, x⁆, ← h2ne, mul_comm, mul_smul, h2, smul_zero]

private noncomputable def swJ (x y z : ExtendedSW K) : ExtendedSW K :=
  ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆

private lemma swJ_cycle (x y z : ExtendedSW K) : swJ x y z = swJ y z x := by
  dsimp only [swJ]; abel

private lemma swJ_swap_left (x y z : ExtendedSW K) : swJ x y z = -swJ y x z := by
  dsimp only [swJ]
  rw [sw_skew y z, sw_neg_right, sw_skew z x, sw_neg_right, sw_skew x y, sw_neg_right]; abel

private lemma swJ_swap_right (x y z : ExtendedSW K) : swJ x y z = -swJ x z y := by
  rw [swJ_cycle, swJ_swap_left, ← swJ_cycle]

private noncomputable def swJ₁ (y z : ExtendedSW K) : ExtendedSW K →ₗ[K] ExtendedSW K :=
  swAdRight ⁅y, z⁆ + (swAdLeft y).comp (swAdLeft z) + (swAdLeft z).comp (swAdRight y)
private noncomputable def swJ₂ (x z : ExtendedSW K) : ExtendedSW K →ₗ[K] ExtendedSW K :=
  (swAdLeft x).comp (swAdRight z) + swAdRight ⁅z, x⁆ + (swAdLeft z).comp (swAdLeft x)
private noncomputable def swJ₃ (x y : ExtendedSW K) : ExtendedSW K →ₗ[K] ExtendedSW K :=
  (swAdLeft x).comp (swAdLeft y) + (swAdLeft y).comp (swAdRight x) + swAdRight ⁅x, y⁆

private lemma swJ₁_apply (y z x : ExtendedSW K) : swJ₁ y z x = swJ x y z := rfl
private lemma swJ₂_apply (x z y : ExtendedSW K) : swJ₂ x z y = swJ x y z := rfl
private lemma swJ₃_apply (x y z : ExtendedSW K) : swJ₃ x y z = swJ x y z := rfl

private lemma swJ_ext_left {y z : ExtendedSW K}
    (hL : ∀ k, swJ (swL K k) y z = 0) (hM : ∀ k, swJ (swM K k) y z = 0)
    (hN : ∀ k, swJ (swN K k) y z = 0) (hY : ∀ k, swJ (swY K k) y z = 0) :
    ∀ x, swJ x y z = 0 := fun x ↦ by
  rw [← swJ₁_apply]
  exact LinearMap.congr_fun (linearMap_ext (f := swJ₁ y z) (g := 0) hL hM hN hY) x

private lemma swJ_ext_mid {x z : ExtendedSW K}
    (hL : ∀ m, swJ x (swL K m) z = 0) (hM : ∀ m, swJ x (swM K m) z = 0)
    (hN : ∀ m, swJ x (swN K m) z = 0) (hY : ∀ m, swJ x (swY K m) z = 0) :
    ∀ y, swJ x y z = 0 := fun y ↦ by
  rw [← swJ₂_apply]
  exact LinearMap.congr_fun (linearMap_ext (f := swJ₂ x z) (g := 0) hL hM hN hY) y

private lemma swJ_ext_right {x y : ExtendedSW K}
    (hL : ∀ n, swJ x y (swL K n) = 0) (hM : ∀ n, swJ x y (swM K n) = 0)
    (hN : ∀ n, swJ x y (swN K n) = 0) (hY : ∀ n, swJ x y (swY K n) = 0) :
    ∀ z, swJ x y z = 0 := fun z ↦ by
  rw [← swJ₃_apply]
  exact LinearMap.congr_fun (linearMap_ext (f := swJ₃ x y) (g := 0) hL hM hN hY) z

private lemma swJ_p213 {x y z : ExtendedSW K} (h : swJ x y z = 0) : swJ y x z = 0 := by
  rw [swJ_swap_left, h, neg_zero]
private lemma swJ_p132 {x y z : ExtendedSW K} (h : swJ x y z = 0) : swJ x z y = 0 := by
  rw [swJ_swap_right, h, neg_zero]
private lemma swJ_p231 {x y z : ExtendedSW K} (h : swJ x y z = 0) : swJ y z x = 0 := by
  rw [← swJ_cycle, h]
private lemma swJ_p312 {x y z : ExtendedSW K} (h : swJ x y z = 0) : swJ z x y = 0 := by
  rw [swJ_cycle, h]
private lemma swJ_p321 {x y z : ExtendedSW K} (h : swJ x y z = 0) : swJ z y x = 0 := by
  rw [swJ_cycle, swJ_swap_left, h, neg_zero]

private lemma swJ_LLL (k m n : ℤ) : swJ (swL K k) (swL K m) (swL K n) = 0 := by
  simp only [swJ, lie_swL_swL, sw_smul_right, smul_smul, show k + (m + n) = k + m + n by omega,
    show m + (n + k) = k + m + n by omega, show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show (((n : K) - m) * ((m + n : ℤ) - k) + ((k : K) - n) * ((n + k : ℤ) - m) +
    ((m : K) - k) * ((k + m : ℤ) - n)) = 0 by push_cast; ring, zero_smul]

private lemma swJ_LLM (k m n : ℤ) : swJ (swL K k) (swL K m) (swM K n) = 0 := by
  simp only [swJ, lie_swL_swM, lie_swM_swL, lie_swL_swL, sw_smul_right, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show ((n : K) * (m + n : ℤ) + (-(n : K)) * (n + k : ℤ) +
    ((m : K) - k) * (-n)) = 0 by push_cast; ring, zero_smul]

private lemma swJ_LLN (k m n : ℤ) : swJ (swL K k) (swL K m) (swN K n) = 0 := by
  simp only [swJ, lie_swL_swN, lie_swN_swL, lie_swL_swL, sw_smul_right, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show ((n : K) * (m + n : ℤ) + (-(n : K)) * (n + k : ℤ) +
    ((m : K) - k) * (-n)) = 0 by push_cast; ring, zero_smul]

private lemma swJ_LLY (k m n : ℤ) : swJ (swL K k) (swL K m) (swY K n) = 0 := by
  simp only [swJ, lie_swL_swY, lie_swY_swL, lie_swL_swL, sw_smul_right, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_sub, ← map_neg, ← map_mul, ← map_add]
  rw [show ((n : ℚ) + (1 - m) / 2) * ((m + n : ℤ) + (1 - k) / 2) +
    (-((n : ℚ) + (1 - k) / 2)) * ((n + k : ℤ) + (1 - m) / 2) +
    ((m : ℚ) - k) * (-((n : ℚ) + (1 - (k + m : ℤ)) / 2)) = 0 by push_cast; ring,
    map_zero, zero_smul]

private lemma swJ_LMM (k m n : ℤ) : swJ (swL K k) (swM K m) (swM K n) = 0 := by
  simp [swJ, sw_neg_right, sw_smul_right, sw_zero_right]

private lemma swJ_LMN (k m n : ℤ) : swJ (swL K k) (swM K m) (swN K n) = 0 := by
  simp only [swJ, lie_swM_swN, lie_swN_swL, lie_swL_swM, lie_swN_swM, sw_smul_right, smul_smul,
    show k + (m + n) = k + m + n by omega, show m + (n + k) = k + m + n by omega,
    show n + (k + m) = k + m + n by omega, ← add_smul]
  rw [show ((-(2 : K)) * (m + n : ℤ) + (-(n : K)) * (-(2 : K)) +
    (m : K) * (2 : K)) = 0 by push_cast; ring, zero_smul]

private lemma swJ_LMY (k m n : ℤ) : swJ (swL K k) (swM K m) (swY K n) = 0 := by
  simp [swJ, sw_smul_right, sw_zero_right]

private lemma swJ_LNN (k m n : ℤ) : swJ (swL K k) (swN K m) (swN K n) = 0 := by
  simp [swJ, sw_neg_right, sw_smul_right, sw_zero_right]

private lemma swJ_LNY (k m n : ℤ) : swJ (swL K k) (swN K m) (swY K n) = 0 := by
  simp only [swJ, lie_swN_swY, lie_swY_swL, lie_swL_swN, lie_swL_swY, lie_swY_swN,
    sw_smul_right, smul_neg, show k + (m + n) = k + m + n by omega,
    show m + (n + k) = k + m + n by omega, show n + (k + m) = k + m + n by omega]
  rw [← neg_smul, ← add_smul, ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_neg, ← map_add]
  rw [show ((m + n : ℤ) + (1 - k) / 2) + (-((n : ℚ) + (1 - k) / 2)) +
    -(m : ℚ) = 0 by push_cast; ring, map_zero, zero_smul]

private lemma swJ_LYY (k m n : ℤ) : swJ (swL K k) (swY K m) (swY K n) = 0 := by
  simp only [swJ, lie_swY_swY, lie_swY_swL, lie_swL_swY, lie_swL_swM, sw_smul_right, smul_smul,
    show k + (m + n + 1) = k + m + n + 1 by omega, show m + (n + k) + 1 = k + m + n + 1 by omega,
    show n + (k + m) + 1 = k + m + n + 1 by omega, ← add_smul]
  simp only [← map_intCast (algebraMap ℚ K), ← map_sub, ← map_neg, ← map_mul, ← map_add]
  rw [show ((m : ℚ) - n) * (m + n + 1 : ℤ) +
    (-((n : ℚ) + (1 - k) / 2)) * (m - (n + k : ℤ)) +
    ((m : ℚ) + (1 - k) / 2) * (n - (k + m : ℤ)) = 0 by push_cast; ring, map_zero, zero_smul]

private lemma swJ_MMM (k m n : ℤ) : swJ (swM K k) (swM K m) (swM K n) = 0 := by
  simp [swJ, sw_zero_right]

private lemma swJ_MMN (k m n : ℤ) : swJ (swM K k) (swM K m) (swN K n) = 0 := by
  simp [swJ, sw_neg_right, sw_smul_right, sw_zero_right]

private lemma swJ_MMY (k m n : ℤ) : swJ (swM K k) (swM K m) (swY K n) = 0 := by
  simp [swJ, sw_zero_right]

private lemma swJ_MNN (k m n : ℤ) : swJ (swM K k) (swN K m) (swN K n) = 0 := by
  simp [swJ, sw_neg_right, sw_smul_right, sw_zero_right, show m + (n + k) = n + (k + m) by omega,
    smul_smul]

private lemma swJ_MNY (k m n : ℤ) : swJ (swM K k) (swN K m) (swY K n) = 0 := by
  simp [swJ, sw_neg_right, sw_smul_right, sw_zero_right]

private lemma swJ_MYY (k m n : ℤ) : swJ (swM K k) (swY K m) (swY K n) = 0 := by
  simp [swJ, sw_smul_right, sw_zero_right]

private lemma swJ_NNN (k m n : ℤ) : swJ (swN K k) (swN K m) (swN K n) = 0 := by
  simp [swJ, sw_zero_right]

private lemma swJ_NNY (k m n : ℤ) : swJ (swN K k) (swN K m) (swY K n) = 0 := by
  simp [swJ, sw_neg_right, sw_zero_right, show k + (m + n) = m + (n + k) by omega]

private lemma swJ_NYY (k m n : ℤ) : swJ (swN K k) (swY K m) (swY K n) = 0 := by
  simp only [swJ, lie_swY_swY, lie_swY_swN, lie_swN_swY, lie_swN_swM, sw_smul_right, sw_neg_right,
    smul_smul, show k + (m + n + 1) = k + m + n + 1 by omega,
    show m + (n + k) + 1 = k + m + n + 1 by omega, show n + (k + m) + 1 = k + m + n + 1 by omega]
  rw [← neg_smul, ← add_smul, ← add_smul, show ((m : K) - n) * 2 + -((m : K) - (n + k : ℤ)) +
    ((n : K) - (k + m : ℤ)) = 0 by push_cast; ring, zero_smul]

private lemma swJ_YYY (k m n : ℤ) : swJ (swY K k) (swY K m) (swY K n) = 0 := by
  simp [swJ, sw_smul_right]

private lemma swJ_L_gen (k : ℤ) (y z : ExtendedSW K) : swJ (swL K k) y z = 0 := by
  refine swJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact swJ_ext_right (swJ_LLL k m) (swJ_LLM k m) (swJ_LLN k m) (swJ_LLY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p132 (swJ_LLM k n m)) (swJ_LMM k m)
      (swJ_LMN k m) (swJ_LMY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p132 (swJ_LLN k n m))
      (fun n ↦ swJ_p132 (swJ_LMN k n m)) (swJ_LNN k m) (swJ_LNY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p132 (swJ_LLY k n m))
      (fun n ↦ swJ_p132 (swJ_LMY k n m)) (fun n ↦ swJ_p132 (swJ_LNY k n m)) (swJ_LYY k m) z

private lemma swJ_M_gen (k : ℤ) (y z : ExtendedSW K) : swJ (swM K k) y z = 0 := by
  refine swJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact swJ_ext_right (fun n ↦ swJ_p312 (swJ_LLM m n k))
      (fun n ↦ swJ_p213 (swJ_LMM m k n)) (fun n ↦ swJ_p213 (swJ_LMN m k n))
      (fun n ↦ swJ_p213 (swJ_LMY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LMM n k m)) (swJ_MMM k m)
      (swJ_MMN k m) (swJ_MMY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LMN n k m))
      (fun n ↦ swJ_p132 (swJ_MMN k n m)) (swJ_MNN k m) (swJ_MNY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LMY n k m))
      (fun n ↦ swJ_p132 (swJ_MMY k n m)) (fun n ↦ swJ_p132 (swJ_MNY k n m)) (swJ_MYY k m) z

private lemma swJ_N_gen (k : ℤ) (y z : ExtendedSW K) : swJ (swN K k) y z = 0 := by
  refine swJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact swJ_ext_right (fun n ↦ swJ_p312 (swJ_LLN m n k))
      (fun n ↦ swJ_p312 (swJ_LMN m n k)) (fun n ↦ swJ_p213 (swJ_LNN m k n))
      (fun n ↦ swJ_p213 (swJ_LNY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p321 (swJ_LMN n m k))
      (fun n ↦ swJ_p312 (swJ_MMN m n k)) (fun n ↦ swJ_p213 (swJ_MNN m k n))
      (fun n ↦ swJ_p213 (swJ_MNY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LNN n k m))
      (fun n ↦ swJ_p231 (swJ_MNN n k m)) (swJ_NNN k m) (swJ_NNY k m) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LNY n k m))
      (fun n ↦ swJ_p231 (swJ_MNY n k m)) (fun n ↦ swJ_p132 (swJ_NNY k n m)) (swJ_NYY k m) z

private lemma swJ_Y_gen (k : ℤ) (y z : ExtendedSW K) : swJ (swY K k) y z = 0 := by
  refine swJ_ext_mid (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) y
  · exact swJ_ext_right (fun n ↦ swJ_p312 (swJ_LLY m n k))
      (fun n ↦ swJ_p312 (swJ_LMY m n k)) (fun n ↦ swJ_p312 (swJ_LNY m n k))
      (fun n ↦ swJ_p213 (swJ_LYY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p321 (swJ_LMY n m k))
      (fun n ↦ swJ_p312 (swJ_MMY m n k)) (fun n ↦ swJ_p312 (swJ_MNY m n k))
      (fun n ↦ swJ_p213 (swJ_MYY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p321 (swJ_LNY n m k))
      (fun n ↦ swJ_p321 (swJ_MNY n m k)) (fun n ↦ swJ_p312 (swJ_NNY m n k))
      (fun n ↦ swJ_p213 (swJ_NYY m k n)) z
  · exact swJ_ext_right (fun n ↦ swJ_p231 (swJ_LYY n k m))
      (fun n ↦ swJ_p231 (swJ_MYY n k m)) (fun n ↦ swJ_p231 (swJ_NYY n k m)) (swJ_YYY k m) z

private lemma sw_leibniz (x y z : ExtendedSW K) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have hJ : swJ x y z = 0 :=
    swJ_ext_left (fun k ↦ swJ_L_gen k y z) (fun k ↦ swJ_M_gen k y z)
      (fun k ↦ swJ_N_gen k y z) (fun k ↦ swJ_Y_gen k y z) x
  have h0 : ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) = 0 := by
    calc ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)
        = ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ := by
            rw [sw_skew ⁅x, y⁆ z, sw_skew x z, sw_neg_right, sub_add_eq_sub_sub,
              sub_neg_eq_add, sub_neg_eq_add, add_assoc, add_comm ⁅z, ⁅x, y⁆⁆ ⁅y, ⁅z, x⁆⁆,
              ← add_assoc]
      _ = swJ x y z := by dsimp [swJ]
      _ = 0 := hJ
  exact sub_eq_zero.mp h0

/-- `LieRing` structure on `ExtendedSW K` over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instLieRing : LieRing (ExtendedSW K) where
  add_lie x y z := by exact sw_add_left x y z
  lie_add x y z := by exact sw_add_right x y z
  lie_self x := by exact sw_self x
  leibniz_lie x y z := by exact sw_leibniz x y z

/-- `LieAlgebra K` structure on `ExtendedSW K` over any commutative `ℚ`-algebra `K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (ExtendedSW K) where
  lie_smul r x y := by exact sw_smul_right r x y

end LieStructure

section GradingAndGeneration

variable (K : Type*) [CommRing K]

/-- Scaled `ℤ`-grading of the $\frac{1}{2}\mathbb{Z}$-grading on `ExtendedSW K`, placing
`swL K n`, `swM K n`, `swN K n` in even degree `2 * n` and `swY K n` in odd degree `2 * n + 1`. -/
noncomputable def swGrading (k : ℤ) : Submodule K (ExtendedSW K) where
  carrier := {x | (∀ m : ℤ, 2 * m ≠ k → x.modeL m = 0 ∧ x.modeM m = 0 ∧ x.modeN m = 0) ∧
    (∀ m : ℤ, 2 * m + 1 ≠ k → x.modeY m = 0)}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl⟩
  add_mem' hx hy := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1, (hy.1 m hm).1],
    by simp [(hx.1 m hm).2.1, (hy.1 m hm).2.1], by simp [(hx.1 m hm).2.2, (hy.1 m hm).2.2]⟩,
    fun m hm ↦ by simp [hx.2 m hm, hy.2 m hm]⟩
  smul_mem' _ {_} hx := ⟨fun m hm ↦ ⟨by simp [(hx.1 m hm).1],
    by simp [(hx.1 m hm).2.1], by simp [(hx.1 m hm).2.2]⟩, fun m hm ↦ by simp [hx.2 m hm]⟩

variable {K}

/-- Membership characterization for `swGrading K k`. -/
theorem mem_swGrading_iff {k : ℤ} {x : ExtendedSW K} :
    x ∈ swGrading K k ↔
      (∀ m : ℤ, 2 * m ≠ k → x.modeL m = 0 ∧ x.modeM m = 0 ∧ x.modeN m = 0) ∧
        (∀ m : ℤ, 2 * m + 1 ≠ k → x.modeY m = 0) := Iff.rfl

@[simp] theorem swL_mem_swGrading (n : ℤ) : swL K n ∈ swGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨by rw [swL_modeL, Finsupp.single_eq_of_ne (by omega)], rfl, rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem swM_mem_swGrading (n : ℤ) : swM K n ∈ swGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨rfl, by rw [swM_modeM, Finsupp.single_eq_of_ne (by omega)], rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem swN_mem_swGrading (n : ℤ) : swN K n ∈ swGrading K (2 * n) :=
  ⟨fun m hm ↦ ⟨rfl, rfl, by rw [swN_modeN, Finsupp.single_eq_of_ne (by omega)]⟩, fun _ _ ↦ rfl⟩
@[simp] theorem swY_mem_swGrading (n : ℤ) : swY K n ∈ swGrading K (2 * n + 1) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun m hm ↦ by rw [swY_modeY, Finsupp.single_eq_of_ne (by omega)]⟩

variable (K) in
private noncomputable def swDecomp : ExtendedSW K →ₗ[K] ⨁ k : ℤ, swGrading K k where
  toFun x :=
    x.modeL.sum (fun n r ↦ swLofElem (swGrading K) (2 * n) (swL K n) (swL_mem_swGrading n) r) +
    x.modeM.sum (fun n r ↦ swLofElem (swGrading K) (2 * n) (swM K n) (swM_mem_swGrading n) r) +
    x.modeN.sum (fun n r ↦ swLofElem (swGrading K) (2 * n) (swN K n) (swN_mem_swGrading n) r) +
    x.modeY.sum (fun n r ↦ swLofElem (swGrading K) (2 * n + 1) (swY K n) (swY_mem_swGrading n) r)
  map_add' x y := by
    simp only [add_modeL, add_modeM, add_modeN, add_modeY, sw_finsupp_sum_lofElem_add]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_modeL, smul_modeM, smul_modeN, smul_modeY,
      sw_finsupp_sum_lofElem_smul, smul_add]

private lemma swDecomp_swL (n : ℤ) : swDecomp K (swL K n) =
    DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n) ⟨swL K n, swL_mem_swGrading n⟩ := by
  dsimp [swDecomp]; simp [swLofElem_zero, swLofElem_one]
private lemma swDecomp_swM (n : ℤ) : swDecomp K (swM K n) =
    DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n) ⟨swM K n, swM_mem_swGrading n⟩ := by
  dsimp [swDecomp]; simp [swLofElem_zero, swLofElem_one]
private lemma swDecomp_swN (n : ℤ) : swDecomp K (swN K n) =
    DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n) ⟨swN K n, swN_mem_swGrading n⟩ := by
  dsimp [swDecomp]; simp [swLofElem_zero, swLofElem_one]
private lemma swDecomp_swY (n : ℤ) : swDecomp K (swY K n) =
    DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n + 1) ⟨swY K n, swY_mem_swGrading n⟩ := by
  dsimp [swDecomp]; simp [swLofElem_zero, swLofElem_one]

private lemma swDecomp_left_inv (x : ExtendedSW K) :
    DirectSum.coeLinearMap (swGrading K) (swDecomp K x) = x := by
  suffices h : (DirectSum.coeLinearMap (swGrading K)).comp (swDecomp K) = LinearMap.id from
    DFunLike.congr_fun h x
  refine linearMap_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [swDecomp_swL, swDecomp_swM, swDecomp_swN, swDecomp_swY]

private lemma swDecomp_right_inv (y : ⨁ k : ℤ, swGrading K k) :
    swDecomp K (DirectSum.coeLinearMap (swGrading K) y) = y := by
  suffices h : (swDecomp K).comp (DirectSum.coeLinearMap (swGrading K)) = LinearMap.id from
    DFunLike.congr_fun h y
  refine DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  obtain ⟨hLMN, hY⟩ := mem_swGrading_iff.mp hv
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hv_eq : v = v.modeL n • swL K n + v.modeM n • swM K n + v.modeN n • swN K n := by
      refine ExtendedSW.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
        (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
      · by_cases hm : m = n
        · subst hm; simp
        · simp [hm, (hLMN m (by omega)).1, Finsupp.single_eq_of_ne]
      · by_cases hm : m = n
        · subst hm; simp
        · simp [hm, (hLMN m (by omega)).2.1, Finsupp.single_eq_of_ne]
      · by_cases hm : m = n
        · subst hm; simp
        · simp [hm, (hLMN m (by omega)).2.2, Finsupp.single_eq_of_ne]
      · simp [hY m (by omega)]
    conv_lhs => rw [hv_eq]
    rw [map_add, map_add, map_smul, map_smul, map_smul, swDecomp_swL, swDecomp_swM, swDecomp_swN,
      ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1; exact Subtype.ext hv_eq.symm
  · have hv_eq : v = v.modeY n • swY K n := by
      refine ExtendedSW.ext (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
        (Finsupp.ext fun m ↦ ?_) (Finsupp.ext fun m ↦ ?_)
      · simp [(hLMN m (by omega)).1]
      · simp [(hLMN m (by omega)).2.1]
      · simp [(hLMN m (by omega)).2.2]
      · by_cases hm : m = n
        · subst hm; simp
        · simp [hm, hY m (by omega), Finsupp.single_eq_of_ne]
    conv_lhs => rw [hv_eq]
    rw [map_smul, swDecomp_swY, ← map_smul]
    congr 1; exact Subtype.ext hv_eq.symm

/-- Canonical `GradedLieAlgebra` instance on `ExtendedSW K` for `swGrading K`. -/
noncomputable instance instGradedLieAlgebraSwGrading [Algebra ℚ K] :
    GradedLieAlgebra (swGrading K) where
  decompose' x :=
    x.modeL.sum (fun n r ↦ DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n)
      ⟨r • swL K n, (swGrading K (2 * n)).smul_mem r (swL_mem_swGrading n)⟩) +
    x.modeM.sum (fun n r ↦ DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n)
      ⟨r • swM K n, (swGrading K (2 * n)).smul_mem r (swM_mem_swGrading n)⟩) +
    x.modeN.sum (fun n r ↦ DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n)
      ⟨r • swN K n, (swGrading K (2 * n)).smul_mem r (swN_mem_swGrading n)⟩) +
    x.modeY.sum (fun n r ↦ DirectSum.lof K ℤ (fun k ↦ swGrading K k) (2 * n + 1)
      ⟨r • swY K n, (swGrading K (2 * n + 1)).smul_mem r (swY_mem_swGrading n)⟩)
  left_inv x := by rw [sw_coeAddMonoidHom_apply]; exact swDecomp_left_inv x
  right_inv y := by rw [sw_coeAddMonoidHom_apply]; exact swDecomp_right_inv y
  bracket_mem {i j x y} hx hy := by
    rw [vadd_eq_add]
    obtain ⟨hxLMN, hxY⟩ := mem_swGrading_iff.mp hx
    obtain ⟨hyLMN, hyY⟩ := mem_swGrading_iff.mp hy
    have hxL := sw_support_eq_of_forall fun a ha ↦ (hxLMN a ha).1
    have hxM := sw_support_eq_of_forall fun a ha ↦ (hxLMN a ha).2.1
    have hxN := sw_support_eq_of_forall fun a ha ↦ (hxLMN a ha).2.2
    have hxY' := sw_support_eq_of_forall hxY
    have hyL := sw_support_eq_of_forall fun a ha ↦ (hyLMN a ha).1
    have hyM := sw_support_eq_of_forall fun a ha ↦ (hyLMN a ha).2.1
    have hyN := sw_support_eq_of_forall fun a ha ↦ (hyLMN a ha).2.2
    have hyY' := sw_support_eq_of_forall hyY
    refine mem_swGrading_iff.mpr ⟨fun k hk ↦ ⟨?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
    · rw [lie_modeL_eq]; exact swBilFinsupp_apply_eq_zero fun m hm n hn ↦
        by have := hxL m hm; have := hyL n hn; omega
    · rw [lie_modeM_eq]; simp only [Finsupp.add_apply]
      rw [swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxL m hm; have := hyM n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxM m hm; have := hyL n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxN m hm; have := hyM n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxM m hm; have := hyN n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxY' m hm; have := hyY' n hn; omega]
      simp
    · rw [lie_modeN_eq]; simp only [Finsupp.add_apply]
      rw [swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxL m hm; have := hyN n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxN m hm; have := hyL n hn; omega, add_zero]
    · rw [lie_modeY_eq]; simp only [Finsupp.add_apply]
      rw [swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxL m hm; have := hyY' n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxY' m hm; have := hyL n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxN m hm; have := hyY' n hn; omega,
        swBilFinsupp_apply_eq_zero fun m hm n hn ↦
          by have := hxY' m hm; have := hyN n hn; omega]
      simp

private lemma swL_signed_mem [Algebra ℚ K] (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ n : ℕ, swL K (s * ((n : ℤ) + 1)) ∈
      LieSubalgebra.lieSpan K (ExtendedSW K) {swL K s, swL K (2 * s)} := by
  set S := LieSubalgebra.lieSpan K (ExtendedSW K) {swL K s, swL K (2 * s)}
  have h1 : swL K s ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have h2 : swL K (2 * s) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  intro n; induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simpa [mul_comm] using h2
    | succ k =>
      have hnz : s * ((k : ℤ) + 1) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hbr : ⁅swL K s, swL K (s * ((k : ℤ) + 2))⁆ =
          ((s * ((k : ℤ) + 1) : ℤ) : K) • swL K (s * ((k : ℤ) + 3)) := by
        rw [lie_swL_swL, show s + s * ((k : ℤ) + 2) = s * ((k : ℤ) + 3) by ring]
        congr 1; push_cast; ring
      have hmem : swL K (s * ((k : ℤ) + 3)) ∈ S := by
        rw [← sw_inv_rat_smul_int_smul (K := K) hnz (swL K (s * ((k : ℤ) + 3))), ← hbr]
        exact S.smul_mem _ (S.lie_mem h1 (by simpa [add_assoc] using ih))
      simpa [add_assoc] using hmem

/-- `ExtendedSW K` is finitely generated as a `K`-Lie algebra by
`{swL K (-2), swL K (-1), swL K 1, swL K 2, swN K 1, swM K 1, swY K 0}`. -/
theorem lieSpan_sw_eq_top [Algebra ℚ K] :
    LieSubalgebra.lieSpan K (ExtendedSW K)
      {swL K (-2), swL K (-1), swL K 1, swL K 2, swN K 1, swM K 1, swY K 0} = ⊤ := by
  set S := LieSubalgebra.lieSpan K (ExtendedSW K)
    {swL K (-2), swL K (-1), swL K 1, swL K 2, swN K 1, swM K 1, swY K 0}
  have hLpos : LieSubalgebra.lieSpan K (ExtendedSW K) {swL K 1, swL K 2} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLneg : LieSubalgebra.lieSpan K (ExtendedSW K) {swL K (-1), swL K (-2)} ≤ S :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl) <;> exact LieSubalgebra.subset_lieSpan (by simp))
  have hLm1 : swL K (-1) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL1 : swL K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hN1 : swN K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hM1 : swM K 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hY0 : swY K 0 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hL0 : swL K 0 ∈ S := by
    have hbr : ⁅swL K (-1), swL K 1⁆ = ((2 : ℤ) : K) • swL K 0 := by
      rw [lie_swL_swL]; congr 1; push_cast; norm_num
    rw [← sw_inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (swL K 0), ← hbr]
    exact S.smul_mem _ (S.lie_mem hLm1 hL1)
  have hL_all : ∀ n : ℤ, swL K n ∈ S := fun n ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [show n = (-1 : ℤ) * (((-n - 1).toNat : ℤ) + 1) by omega]
      simpa only [mul_neg_one] using hLneg (swL_signed_mem (-1) (Or.inr rfl) (-n - 1).toNat)
    · exact hL0
    · rw [show n = (1 : ℤ) * (((n - 1).toNat : ℤ) + 1) by omega]
      exact hLpos (swL_signed_mem 1 (Or.inl rfl) (n - 1).toNat)
  have hN_all : ∀ n : ℤ, swN K n ∈ S := fun n ↦
    (show ⁅swL K (n - 1), swN K 1⁆ = swN K n by simp) ▸ S.lie_mem (hL_all (n - 1)) hN1
  have hM_all : ∀ n : ℤ, swM K n ∈ S := fun n ↦
    (show ⁅swL K (n - 1), swM K 1⁆ = swM K n by simp) ▸ S.lie_mem (hL_all (n - 1)) hM1
  have hY_all : ∀ n : ℤ, swY K n ∈ S := fun n ↦ by
    by_cases hn : n = 1
    · subst hn; exact (show ⁅swN K 1, swY K 0⁆ = swY K 1 by simp) ▸ S.lie_mem hN1 hY0
    · have hq : ((0 : ℚ) + (1 - (n : ℤ)) / 2) ≠ 0 := by
        have h1 : (n : ℚ) ≠ 1 := by exact_mod_cast hn
        rw [zero_add]
        intro h; apply h1; linarith
      have hinv : algebraMap ℚ K (((0 : ℚ) + (1 - n) / 2)⁻¹) •
          (algebraMap ℚ K ((0 : ℚ) + (1 - n) / 2) • swY K n) = swY K n := by
        rw [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]
      rw [← hinv, ← show ⁅swL K n, swY K 0⁆ = algebraMap ℚ K ((0 : ℚ) + (1 - n) / 2) • swY K n
        by simp]
      exact S.smul_mem _ (S.lie_mem (hL_all n) hY0)
  rw [eq_top_iff]; intro x _
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  exact S.add_mem (S.add_mem (S.add_mem
    (sum_mem fun n _ ↦ S.smul_mem _ (hL_all n)) (sum_mem fun n _ ↦ S.smul_mem _ (hM_all n)))
    (sum_mem fun n _ ↦ S.smul_mem _ (hN_all n))) (sum_mem fun n _ ↦ S.smul_mem _ (hY_all n))

/-- `ExtendedSW K` is nonabelian whenever `K` is nontrivial. -/
theorem sw_nonabelian [Algebra ℚ K] [Nontrivial K] : ¬ IsLieAbelian (ExtendedSW K) := by
  intro h
  have h0 : ⁅swN K 0, swY K 0⁆ = 0 := h.trivial (swN K 0) (swY K 0)
  rw [lie_swN_swY, zero_add] at h0
  exact one_ne_zero (α := K) (by simpa using congrArg (fun v : ExtendedSW K ↦ v.modeY 0) h0)

end GradingAndGeneration

end ExtendedSW

end Papers.arxiv_2408_14160
