module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear Algebra over `ι → ZMod 2`

Shared `ZMod 2` vector-space and affine-subspace helpers used across deterministic direct sums,
the skew measure, the skew extractor, and compression: orthogonal complements `orthSub`,
rank-nullity and involutivity (`orthSub_orthSub`), lattice duality (`orthSub_sup`, `orthSub_inf`),
hyperplane direction (`direction_parityHyperplane`), and characteristic-2 addition identities
(`zmod2_add_self`, `zmod2_add_add_self`).

## Main definitions

* `orthSub`: orthogonal complement `D^⊥ = {z | ∀ v ∈ D, z ⬝ᵥ v = 0}` under the standard pairing.

## Main results

* `finrank_add_finrank_orthSub`: `dim(D) + dim(D^⊥) = |ι|`.
* `orthSub_orthSub`: `(D^⊥)^⊥ = D`.
* `orthSub_sup`, `orthSub_inf`: `(D₁ ⊔ D₂)^⊥ = D₁^⊥ ⊓ D₂^⊥` and `(D₁ ⊓ D₂)^⊥ = D₁^⊥ ⊔ D₂^⊥`.
* `direction_parityHyperplane`: direction of `{x | a ⬝ᵥ x = b}` equals `(span {a})^⊥`.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators

section LinearZMod2

variable {ι : Type*}

/-- Characteristic-2 identity: `x + x = 0` in `ι → ZMod 2`. -/
theorem zmod2_add_self (x : ι → ZMod 2) : x + x = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext i
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h, h11]

/-- Characteristic-2 involution: `x + s + s = x` in `ι → ZMod 2`. -/
theorem zmod2_add_add_self (x s : ι → ZMod 2) : x + s + s = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

/-- Orthogonal complement `D^⊥ = {z | ∀ v ∈ D, z ⬝ᵥ v = 0}` under the standard `ZMod 2` pairing. -/
@[expose] def orthSub [Fintype ι] (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {z | ∀ v ∈ D, dotProduct z v = 0}
  add_mem' ha hb v hv := by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha v hv := by rw [smul_dotProduct, ha v hv, smul_zero]

theorem mem_orthSub [Fintype ι] {D : Submodule (ZMod 2) (ι → ZMod 2)} {z : ι → ZMod 2} :
    z ∈ orthSub D ↔ ∀ v ∈ D, dotProduct z v = 0 := by rfl

theorem orthSub_antitone [Fintype ι] {D₁ D₂ : Submodule (ZMod 2) (ι → ZMod 2)} (h : D₁ ≤ D₂) :
    orthSub D₂ ≤ orthSub D₁ := fun _ hz v hv => hz v (h hv)

theorem le_orthSub_orthSub [Fintype ι] (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    D ≤ orthSub (orthSub D) := fun v hv z hz => by
  rw [dotProduct_comm]
  exact hz v hv

@[simp] theorem orthSub_bot [Fintype ι] :
    orthSub (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊤ := by
  ext z; simp [mem_orthSub]

@[simp] theorem orthSub_top [Fintype ι] :
    orthSub (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊥ := by
  classical
  ext z
  simp only [mem_orthSub, Submodule.mem_top, forall_const, Submodule.mem_bot]
  constructor
  · intro hz
    ext i
    simpa [dotProduct_single] using hz (Pi.single i 1)
  · intro hz v; simp [hz]

theorem finrank_add_finrank_orthSub [Fintype ι] (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) D + Module.finrank (ZMod 2) (orthSub D) = Fintype.card ι := by
  classical
  let φ : (ι → ZMod 2) →ₗ[ZMod 2] (D →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun z =>
        { toFun := fun v => dotProduct z v.1
          map_add' := fun u v => dotProduct_add z u.1 v.1
          map_smul' := fun c u => by simp [dotProduct_smul] }
      map_add' := fun z₁ z₂ => by ext v; exact add_dotProduct z₁ z₂ v.1
      map_smul' := fun c z => by ext v; simp [smul_dotProduct] }
  have hker : LinearMap.ker φ = orthSub D := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall, mem_orthSub]
    rfl
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨Ψ, hΨ⟩ := ψ.exists_extend (p := D)
    refine ⟨fun i => Ψ (Pi.single i 1), ?_⟩
    ext ⟨v, hv⟩
    have hv_sum : v = ∑ i : ι, v i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change dotProduct (fun i => Ψ (Pi.single i 1)) v = ψ ⟨v, hv⟩
    calc
      dotProduct (fun i => Ψ (Pi.single i 1)) v
        = ∑ i : ι, v i * Ψ (Pi.single i 1) := by
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = Ψ (∑ i : ι, v i • Pi.single i (1 : ZMod 2)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => by simp
      _ = Ψ v := by rw [← hv_sum]
      _ = ψ ⟨v, hv⟩ := by
            have := congr_arg (fun g => g ⟨v, hv⟩) hΨ
            simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hrn
  exact hrn

@[simp] theorem orthSub_orthSub [Fintype ι] (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthSub (orthSub D) = D := by
  have h1 := finrank_add_finrank_orthSub D
  have h2 := finrank_add_finrank_orthSub (orthSub D)
  exact (Submodule.eq_of_le_of_finrank_eq (le_orthSub_orthSub D) (by omega)).symm

theorem orthSub_sup [Fintype ι] (D₁ D₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthSub (D₁ ⊔ D₂) = orthSub D₁ ⊓ orthSub D₂ := by
  ext z
  simp only [mem_orthSub, Submodule.mem_inf]
  constructor
  · intro hz
    exact ⟨fun v hv => hz v (Submodule.mem_sup_left hv),
      fun v hv => hz v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [dotProduct_add, h1 v₁ hv₁, h2 v₂ hv₂, add_zero]

theorem orthSub_inf [Fintype ι] (D₁ D₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthSub (D₁ ⊓ D₂) = orthSub D₁ ⊔ orthSub D₂ := by
  have h := orthSub_sup (orthSub D₁) (orthSub D₂)
  rw [orthSub_orthSub, orthSub_orthSub] at h
  have h2 := congr_arg orthSub h
  rw [orthSub_orthSub] at h2
  exact h2.symm

/-- Direction of any nonempty parity hyperplane `{x | a ⬝ᵥ x = b}` equals `(span {a})^⊥`. -/
theorem direction_parityHyperplane [Fintype ι] {a : ι → ZMod 2} {b : ZMod 2}
    {x₀ : ι → ZMod 2} (hx₀ : x₀ ∈ ParityTree.parityHyperplane a b) :
    (ParityTree.parityHyperplane a b).direction = orthSub (Submodule.span (ZMod 2) {a}) := by
  have hx₀' : dotProduct a x₀ = b := (ParityTree.mem_parityHyperplane a b x₀).mp hx₀
  ext v
  simp only [mem_orthSub, Submodule.mem_span_singleton]
  constructor
  · rintro hv w ⟨c, rfl⟩
    have hvx : v + x₀ ∈ ParityTree.parityHyperplane a b :=
      AffineSubspace.vadd_mem_of_mem_direction hv hx₀
    have hdot : dotProduct a (v + x₀) = b := (ParityTree.mem_parityHyperplane a b _).mp hvx
    rw [dotProduct_add, hx₀'] at hdot
    have hav : dotProduct a v = 0 := add_right_cancel (hdot.trans (zero_add b).symm)
    rw [dotProduct_comm, smul_dotProduct, hav, smul_zero]
  · intro hv
    have hav : dotProduct a v = 0 := by
      rw [dotProduct_comm]
      exact hv a ⟨1, one_smul _ _⟩
    have hvx : v + x₀ ∈ ParityTree.parityHyperplane a b := by
      rw [ParityTree.mem_parityHyperplane, dotProduct_add, hav, hx₀', zero_add]
    simpa using AffineSubspace.vsub_mem_direction hvx hx₀

/-- Adding a vector `v ∉ M` to a subspace `M` increases `finrank` by `1`. -/
theorem finrank_span_insert_of_not_mem (M : Submodule (ZMod 2) (ι → ZMod 2))
    {v : ι → ZMod 2} (hv : v ∉ M) [Module.Finite (ZMod 2) (ι → ZMod 2)] :
    Module.finrank (ZMod 2) ↥(M ⊔ Submodule.span (ZMod 2) {v}) =
      Module.finrank (ZMod 2) M + 1 := by
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ M.zero_mem)
  have hdisj : Disjoint M (Submodule.span (ZMod 2) {v}) := by
    rw [Submodule.disjoint_def]
    intro w hwM hwv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwv
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hwM; exact (hv hwM).elim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span (ZMod 2) {v})
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (ι → ZMod 2))) = 1 :=
    finrank_span_singleton hv0
  omega

end LinearZMod2

end Papers.arxiv_2412_06552
