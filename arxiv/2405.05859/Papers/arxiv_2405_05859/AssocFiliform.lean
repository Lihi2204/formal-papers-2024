module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2405_05859.Defs

/-!
# Null-Filiform and Filiform Associative Commutative Poisson Algebras

Abelian subalgebra and ideal dimension invariants for the complex Poisson algebras built on
null-filiform and filiform associative commutative algebras ($\mathcal{P}_0^n$ and
$\mathcal{P}_{1,1}^n, \dots, \mathcal{P}_{1,5}^n$):
- The $n$-dimensional null-filiform Poisson algebra `PoissonAlgebra.NullFiliform` with
  `PoissonAlgebra.nullFiliformBracket` ($\mathcal{P}_0^n$), satisfying $\alpha = \beta =
  \lceil n / 2 \rceil$.
- The first filiform associative algebra `PoissonAlgebra.FiliformAssoc1` carrying the three
  Poisson brackets `PoissonAlgebra.filiformBracket11`, `PoissonAlgebra.filiformBracket12`, and
  `PoissonAlgebra.filiformBracket13` ($\mathcal{P}_{1,1}^n, \mathcal{P}_{1,2}^n,
  \mathcal{P}_{1,3}^n$), satisfying $\alpha = \beta = \lceil (n + 1) / 2 \rceil$.
- The second filiform associative algebra `PoissonAlgebra.FiliformAssoc2` carrying the two
  Poisson brackets `PoissonAlgebra.filiformBracket14` and `PoissonAlgebra.filiformBracket15`
  ($\mathcal{P}_{1,4}^n, \mathcal{P}_{1,5}^n$), satisfying $\alpha = \beta = \lceil n / 2 \rceil$.

## Main declarations

- `PoissonAlgebra.NullFiliform`, `PoissonAlgebra.nullFiliformBracket`,
  `PoissonAlgebra.isPoissonBracket_nullFiliformBracket`, `PoissonAlgebra.nullFiliform_alpha_eq_beta`
- `PoissonAlgebra.FiliformAssoc1`, `PoissonAlgebra.filiformBracket11`,
  `PoissonAlgebra.filiformBracket12`, `PoissonAlgebra.filiformBracket13`,
  `PoissonAlgebra.isPoissonBracket_filiformBracket11`,
  `PoissonAlgebra.isPoissonBracket_filiformBracket12`,
  `PoissonAlgebra.isPoissonBracket_filiformBracket13`,
  `PoissonAlgebra.filiform11_alpha_eq_beta`, `PoissonAlgebra.filiform12_alpha_eq_beta`,
  `PoissonAlgebra.filiform13_alpha_eq_beta`
- `PoissonAlgebra.FiliformAssoc2`, `PoissonAlgebra.filiformBracket14`,
  `PoissonAlgebra.filiformBracket15`, `PoissonAlgebra.isPoissonBracket_filiformBracket14`,
  `PoissonAlgebra.isPoissonBracket_filiformBracket15`,
  `PoissonAlgebra.filiform14_alpha_eq_beta`, `PoissonAlgebra.filiform15_alpha_eq_beta`

## Source correspondence

- Section 5.2, Poisson algebras $\mathcal{P}_0^n$ and $\mathcal{P}_{1,1}^n, \dots,
  \mathcal{P}_{1,5}^n$, and Section 5.2 remark: `PoissonAlgebra.nullFiliform_alpha_eq_beta`,
  `PoissonAlgebra.filiform11_alpha_eq_beta`, `PoissonAlgebra.filiform12_alpha_eq_beta`,
  `PoissonAlgebra.filiform13_alpha_eq_beta`, `PoissonAlgebra.filiform14_alpha_eq_beta`,
  `PoissonAlgebra.filiform15_alpha_eq_beta`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

section LinearAlgebraHelpers

private lemma linearIndependent_of_coord {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite ι] {v : ι → V} (coord : ι → V →ₗ[F] F)
    (hdiag : ∀ i, coord i (v i) = 1) (hoff : ∀ i j, i ≠ j → coord i (v j) = 0) :
    LinearIndependent F v := by
  let _ := Fintype.ofFinite ι; rw [Fintype.linearIndependent_iff]; intro g hg i
  have hi := congrArg (coord i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hi
  · simpa [map_smul, hdiag i] using hi
  · intro j _ hji; rw [map_smul, hoff i j hji.symm, smul_zero]
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma finrank_span_of_coord {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {v : ι → V} (coord : ι → V →ₗ[F] F)
    (hdiag : ∀ i, coord i (v i) = 1) (hoff : ∀ i j, i ≠ j → coord i (v j) = 0) :
    Module.finrank F (Submodule.span F (Set.range v)) = Fintype.card ι :=
  finrank_span_eq_card (linearIndependent_of_coord coord hdiag hoff)

private lemma bilinear_zero_on_span {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s : Set P} (h : ∀ x ∈ s, ∀ y ∈ s, f x y = 0) :
    ∀ x ∈ Submodule.span R s, ∀ y ∈ Submodule.span R s, f x y = 0 := by
  intro x hx
  refine Submodule.span_induction (fun u hu y hy ↦ ?_) (fun _ _ ↦ by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ y hy ↦ by
      rw [map_add, LinearMap.add_apply, ih₁ y hy, ih₂ y hy, add_zero])
    (fun r u _ ih y hy ↦ by rw [map_smul, LinearMap.smul_apply, ih y hy, smul_zero]) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add, hv₁, hv₂, add_zero])
    (fun r v _ hv ↦ by rw [map_smul, hv, smul_zero]) hy

private lemma bilinear_mem_on_span_top {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s t : Set P} (ht : Submodule.span R t = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ Submodule.span R s) :
    ∀ x ∈ Submodule.span R s, ∀ y : P, f x y ∈ Submodule.span R s := by
  intro x hx y; have hy : y ∈ Submodule.span R t := ht.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun r u _ ih ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ih) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂)
    (fun r v _ hv ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hv) hy

private lemma finrank_eq_finrank_map_add_inf_ker {F P V : Type*} [Field F]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    [AddCommGroup V] [Module F V]
    (A : Submodule F P) (f : P →ₗ[F] V) :
    Module.finrank F A =
      Module.finrank F (A.map f) + Module.finrank F ↥(A ⊓ LinearMap.ker f) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  have hrange : LinearMap.range (f.domRestrict A) = A.map f := by ext v; simp [Submodule.mem_map]
  let eKer : LinearMap.ker (f.domRestrict A) ≃ₗ[F] ↥(A ⊓ LinearMap.ker f) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [hrange, eKer.finrank_eq] at h1; exact h1.symm

private lemma finrank_le_of_outside_range_zero {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {n m : ℕ} (c : P →ₗ[K] (Fin n → K))
    (hc : Function.Injective c) (S : Submodule K P) (idx : Fin m → Fin n)
    (hs : ∀ x ∈ S, ∀ i : Fin n, (∀ j : Fin m, idx j ≠ i) → c x i = 0) :
    Module.finrank K S ≤ m := by
  let f : S →ₗ[K] (Fin m → K) :=
    { toFun := fun x j ↦ c x.1 (idx j)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| hc <| funext fun i ↦ by
    by_cases hi : ∃ j : Fin m, idx j = i
    · obtain ⟨j, rfl⟩ := hi; exact congrFun hxy j
    · push Not at hi; rw [hs x.1 x.2 i hi, hs y.1 y.2 i hi]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by rw [Module.finrank_fin_fun])

private lemma pi_single_apply_eq_zero {R : Type*} [Zero R] {n : ℕ} {a b : Fin n}
    (hab : a.1 ≠ b.1) (r : R) : (Pi.single a r : Fin n → R) b = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ R) (fun h ↦ hab (congrArg Fin.val h).symm) r

private lemma finrank_span_single_idx_eq {P : Type*} [AddCommGroup P] [Module ℂ P]
    {n k : ℕ} (e : P ≃ₗ[ℂ] (Fin n → ℂ)) (idx : Fin k → Fin n)
    (hinj : Function.Injective idx) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin k ↦ e.symm (Pi.single (idx j) 1))) =
      k := by
  rw [finrank_span_of_coord (fun j ↦ (LinearMap.proj (idx j)).comp e.toLinearMap)]
  · simp only [Fintype.card_fin]
  · intro j; simp
  · intro j₁ j₂ hne; simp [Pi.single_eq_of_ne (hinj.ne hne)]

private lemma finrank_span_single_idx_ge {P : Type*} [AddCommGroup P] [Module ℂ P]
    [FiniteDimensional ℂ P] {n k : ℕ} (e : P ≃ₗ[ℂ] (Fin n → ℂ)) (idx : Fin k → Fin n)
    (hinj : Function.Injective idx) (S : Submodule ℂ P)
    (hmem : ∀ j : Fin k, e.symm (Pi.single (idx j) 1) ∈ S) :
    k ≤ Module.finrank ℂ S := by
  have hle : Submodule.span ℂ (Set.range fun j : Fin k ↦ e.symm (Pi.single (idx j) 1)) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hmem j
  exact (finrank_span_single_idx_eq e idx hinj).symm ▸ Submodule.finrank_mono hle

end LinearAlgebraHelpers

namespace PoissonAlgebra

private lemma alpha_eq_beta_of_bounds {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [IsScalarTower ℂ P P] [FiniteDimensional ℂ P] {B : P →ₗ[ℂ] P →ₗ[ℂ] P} {k : ℕ}
    (hup : alpha ℂ B ≤ k) (hlow : k ≤ beta ℂ B) : alpha ℂ B = k ∧ beta ℂ B = k :=
  ⟨le_antisymm hup (hlow.trans (beta_le_alpha ℂ B)),
    le_antisymm ((beta_le_alpha ℂ B).trans hup) hlow⟩

section ShiftMulHelpers

/-- Coordinate-shifted product `(x * y)_k = ∑_{i+j+1=k} x_i y_j` on `Fin n → R`. -/
def shiftMul {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) (k : Fin n) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i.1 + j.1 + 1 = k.1 then x i * y j else 0

/-- Left additivity of `shiftMul`. -/
lemma shiftMul_add_left {R : Type*} [CommRing R] {n : ℕ} (x y z : Fin n → R) (k : Fin n) :
    shiftMul (x + y) z k = shiftMul x z k + shiftMul y z k := by
  simp only [shiftMul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Right additivity of `shiftMul`. -/
lemma shiftMul_add_right {R : Type*} [CommRing R] {n : ℕ} (x y z : Fin n → R) (k : Fin n) :
    shiftMul x (y + z) k = shiftMul x y k + shiftMul x z k := by
  simp only [shiftMul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Left zero property of `shiftMul`. -/
lemma shiftMul_zero_left {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (k : Fin n) :
    shiftMul 0 x k = 0 := by simp [shiftMul]

/-- Right zero property of `shiftMul`. -/
lemma shiftMul_zero_right {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (k : Fin n) :
    shiftMul x 0 k = 0 := by simp [shiftMul]

/-- Scalar compatibility of `shiftMul` in the first argument. -/
lemma shiftMul_smul_left {R : Type*} [CommRing R] {n : ℕ} (r : R) (x y : Fin n → R)
    (k : Fin n) : shiftMul (r • x) y k = r * shiftMul x y k := by
  simp only [shiftMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Commutativity of `shiftMul`. -/
lemma shiftMul_comm {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) (k : Fin n) :
    shiftMul x y k = shiftMul y x k := by
  simp only [shiftMul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [show i.1 + j.1 + 1 = j.1 + i.1 + 1 by omega, mul_comm]

/-- Associativity of `shiftMul`. -/
lemma shiftMul_assoc {R : Type*} [CommRing R] {n : ℕ} (x y z : Fin n → R) (m : Fin n) :
    shiftMul (shiftMul x y) z m = shiftMul x (shiftMul y z) m := by
  have hlhs : ∀ u v w : Fin n → R, shiftMul (shiftMul u v) w m =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i.1 + j.1 + l.1 + 2 = m.1 then u i * v j * w l else 0 := by
    intro u v w; simp only [shiftMul, Finset.sum_mul, ite_mul, zero_mul]
    calc ∑ a : Fin n, ∑ l : Fin n, (if a.1 + l.1 + 1 = m.1 then
          ∑ i : Fin n, ∑ j : Fin n, if i.1 + j.1 + 1 = a.1 then u i * v j * w l else 0 else 0)
        = ∑ a : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            if a.1 + l.1 + 1 = m.1 ∧ i.1 + j.1 + 1 = a.1 then u i * v j * w l else 0 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            by_cases h : a.1 + l.1 + 1 = m.1 <;> simp [h]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin n,
            if a.1 + l.1 + 1 = m.1 ∧ i.1 + j.1 + 1 = a.1 then u i * v j * w l else 0 := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; arg 2; ext a; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            if i.1 + j.1 + l.1 + 2 = m.1 then u i * v j * w l else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases h : i.1 + j.1 + l.1 + 2 = m.1
          · rw [Finset.sum_eq_single ⟨i.1 + j.1 + 1, by omega⟩]
            · split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
            · intro a _ hne; have hne' : a.1 ≠ i.1 + j.1 + 1 := fun hv ↦ hne (Fin.ext hv)
              simp [hne'.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [h, ↓reduceIte]
            exact Finset.sum_eq_zero fun a _ ↦ by split_ifs <;> first | rfl | (exfalso; omega)
  have hcom : shiftMul y z = shiftMul z y := funext (shiftMul_comm y z)
  have hrhs : shiftMul x (shiftMul y z) m =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i.1 + j.1 + l.1 + 2 = m.1 then x i * y j * z l else 0 := by
    rw [shiftMul_comm x (shiftMul y z), hcom, hlhs z y x]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by
        rw [show l.1 + j.1 + i.1 + 2 = i.1 + j.1 + l.1 + 2 by omega]; split_ifs <;> ring
  rw [hlhs x y z, hrhs]

private lemma eq_zero_of_shiftMul_self {K : Type*} [Field K] {n : ℕ} {x : Fin n → K} {b : ℕ}
    (hb : ∀ i : Fin n, i.1 < b → ∃ k : Fin n, k.1 = 2 * i.1 + 1 ∧ shiftMul x x k = 0) :
    ∀ i : Fin n, i.1 < b → x i = 0 := by
  intro i hi
  induction hm : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    subst hm; obtain ⟨k, hk, h0⟩ := hb i hi; simp only [shiftMul, hk] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [Finset.sum_eq_single i] at h0
      · have hdiag : i.1 + i.1 + 1 = 2 * i.1 + 1 := by omega
        simp only [hdiag, ↓reduceIte] at h0; exact mul_self_eq_zero.mp h0
      · intro c _ hci; have hcv : c.1 ≠ i.1 := fun hv ↦ hci (Fin.ext hv)
        simp only [show ¬ (i.1 + c.1 + 1 = 2 * i.1 + 1) by omega, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ hai; refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases heq : a.1 + c.1 + 1 = 2 * i.1 + 1
      · have hav : a.1 ≠ i.1 := fun hv ↦ hai (Fin.ext hv)
        by_cases hal : a.1 < i.1
        · simp only [heq, ↓reduceIte, ih a.1 hal a (by omega) rfl, zero_mul]
        · simp only [heq, ↓reduceIte, ih c.1 (by omega) c (by omega) rfl, mul_zero]
      · simp only [heq, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma shiftMul_zero_coord {R : Type*} [CommRing R] {n : ℕ} (h : 0 < n)
    (x y : Fin n → R) : shiftMul x y ⟨0, h⟩ = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma shiftMul_single_ge_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (r : R) {c k : Fin n} (hc : n - 2 ≤ c.1) (hk : k.1 + 1 < n) (y : Fin n → R) :
    shiftMul (r • Pi.single c 1) y k = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : i.1 + j.1 + 1 = k.1
    · simp [hij, pi_single_apply_eq_zero (by omega : c.1 ≠ i.1) (1 : R)]
    · simp [hij]

private lemma shiftMul_eq_zero_of_lt_left {R : Type*} [CommRing R] {n : ℕ} {x y : Fin n → R}
    {b : ℕ} (hx : ∀ i : Fin n, i.1 < b → x i = 0) {k : Fin n} (hk : k.1 < b) :
    shiftMul x y k = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : i.1 + j.1 + 1 = k.1
    · simp [hij, hx i (by omega)]
    · simp [hij]

private lemma shiftMul_eq_zero_of_lt_both {R : Type*} [CommRing R] {n : ℕ} {x y : Fin n → R}
    {b : ℕ} (hx : ∀ i : Fin n, i.1 < b → x i = 0)
    (hy : ∀ i : Fin n, i.1 < b → y i = 0) {k : Fin n} (hk : k.1 < 2 * b + 1) :
    shiftMul x y k = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : i.1 + j.1 + 1 = k.1
    · by_cases hi : i.1 < b
      · simp [hij, hx i hi]
      · simp [hij, hy j (by omega)]
    · simp [hij]

private lemma shiftMul_single_single {R : Type*} [CommRing R] {n : ℕ} (p q k : Fin n) :
    shiftMul (Pi.single p (1 : R)) (Pi.single q 1) k =
      if p.1 + q.1 + 1 = k.1 then 1 else 0 := by
  simp only [shiftMul]; rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq; simp [Pi.single_eq_of_ne hbq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ hap; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne hap]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Skew-symmetric rank-one bracket `B x y = (e x a * e y b - e y a * e x b) • e.symm (e_c)`. -/
def rankOneBracket {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] {n : ℕ}
    (e : P ≃ₗ[R] (Fin n → R)) (a b c : Fin n) : P →ₗ[R] P →ₗ[R] P where
  toFun x :=
    { toFun := fun y ↦ (e x a * e y b - e y a * e x b) • e.symm (Pi.single c 1)
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, Pi.add_apply, ← add_smul]; congr 1; ring
      map_smul' := fun r y ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
        congr 1; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [map_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← add_smul]; congr 1; ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, LinearMap.smul_apply, smul_smul]; congr 1; ring

private lemma isPoissonBracket_rankOneBracket {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] {n : ℕ} (e : P ≃ₗ[R] (Fin n → R)) {a b c : Fin n} (hca : c ≠ a)
    (hmul_ab : ∀ x y : P, e (x * y) a = 0 ∧ e (x * y) b = 0)
    (hann_c : ∀ r : R, ∀ y : P, (r • e.symm (Pi.single c 1)) * y = 0) :
    IsPoissonBracket (rankOneBracket e a b c) := by
  rw [isPoissonBracket_iff]
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp [rankOneBracket, sub_self]
  · have hca0 : (Pi.single c (1 : R) : Fin n → R) a = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ R) hca.symm 1
    simp only [rankOneBracket, LinearMap.coe_mk, AddHom.coe_mk, map_smul, e.apply_symm_apply,
      hca0, smul_smul, ← add_smul]
    convert zero_smul R (e.symm (Pi.single c 1)); ring
  · obtain ⟨ha, hb⟩ := hmul_ab x y
    have hL : rankOneBracket e a b c (x * y) z = 0 := by simp [rankOneBracket, ha, hb]
    have hR1 : rankOneBracket e a b c x z * y = 0 := hann_c _ y
    have hR2 : x * rankOneBracket e a b c y z = 0 := by rw [mul_comm]; exact hann_c _ x
    rw [hL, hR1, hR2, add_zero]

end ShiftMulHelpers

/-- Carrier of the $n$-dimensional null-filiform associative commutative algebra $\mathcal{P}_0^n$
over `R`, with multiplication $e_i \circ e_j = e_{i+j}$ for $2 \leq i + j \leq n$. -/
@[ext]
structure NullFiliform (R : Type*) (n : ℕ) where
  /-- Coordinates in the standard basis $e_1, \dots, e_n$. -/
  coords : Fin n → R

namespace NullFiliform

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

instance : Zero (NullFiliform R n) := ⟨⟨0⟩⟩
instance : Add (NullFiliform R n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (NullFiliform R n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (NullFiliform R n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (NullFiliform R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul ℤ (NullFiliform R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul R (NullFiliform R n) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩
instance : Mul (NullFiliform R n) := ⟨fun x y ↦ ⟨shiftMul x.coords y.coords⟩⟩

@[simp] lemma zero_coords : (0 : NullFiliform R n).coords = 0 := rfl
@[simp] lemma add_coords (x y : NullFiliform R n) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : NullFiliform R n) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : NullFiliform R n) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : NullFiliform R n) : (r • x).coords = r • x.coords := rfl

/-- Commutative additive group structure on `NullFiliform`. -/
instance : AddCommGroup (NullFiliform R n) :=
  Function.Injective.addCommGroup NullFiliform.coords (fun _ _ ↦ NullFiliform.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative associative ring structure on `NullFiliform`. -/
instance : NonUnitalCommRing (NullFiliform R n) :=
  { (inferInstance : AddCommGroup (NullFiliform R n)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦
      NullFiliform.ext (funext (shiftMul_add_right x.coords y.coords z.coords))
    right_distrib := fun x y z ↦
      NullFiliform.ext (funext (shiftMul_add_left x.coords y.coords z.coords))
    zero_mul := fun x ↦ NullFiliform.ext (funext (shiftMul_zero_left x.coords))
    mul_zero := fun x ↦ NullFiliform.ext (funext (shiftMul_zero_right x.coords))
    mul_assoc := fun x y z ↦
      NullFiliform.ext (funext (shiftMul_assoc x.coords y.coords z.coords))
    mul_comm := fun x y ↦ NullFiliform.ext (funext (shiftMul_comm x.coords y.coords)) }

/-- `R`-module structure on `NullFiliform`. -/
instance : Module R (NullFiliform R n) :=
  Function.Injective.module R
    { toFun := NullFiliform.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ NullFiliform.ext) (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `NullFiliform`. -/
instance : IsScalarTower R (NullFiliform R n) (NullFiliform R n) where
  smul_assoc r x y := NullFiliform.ext (funext (shiftMul_smul_left r x.coords y.coords))

end CommRing

/-- Canonical `R`-linear equivalence between `NullFiliform R n` and `Fin n → R`. -/
def toPiEquiv (R : Type*) [CommRing R] (n : ℕ) : NullFiliform R n ≃ₗ[R] (Fin n → R) where
  toFun := NullFiliform.coords
  invFun := NullFiliform.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toPiEquiv_apply {R : Type*} [CommRing R] {n : ℕ} (x : NullFiliform R n) :
    toPiEquiv R n x = x.coords := rfl

@[simp] lemma toPiEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    (toPiEquiv R n).symm f = ⟨f⟩ := rfl

section Field

variable (K : Type*) [Field K] (n : ℕ)

/-- `NullFiliform K n` is finite-dimensional over `K`. -/
instance : FiniteDimensional K (NullFiliform K n) := (toPiEquiv K n).symm.finiteDimensional

/-- The dimension of `NullFiliform K n` over `K` is $n$. -/
@[simp]
theorem finrank_nullFiliform : Module.finrank K (NullFiliform K n) = n :=
  (toPiEquiv K n).finrank_eq.trans (Module.finrank_fin_fun K)

end Field

end NullFiliform

/-- The identically zero Poisson bracket on `NullFiliform R n`, defining $\mathcal{P}_0^n$. -/
def nullFiliformBracket (R : Type*) [CommRing R] (n : ℕ) :
    NullFiliform R n →ₗ[R] NullFiliform R n →ₗ[R] NullFiliform R n := 0

/-- `nullFiliformBracket R n` is a Poisson bracket on `NullFiliform R n`. -/
theorem isPoissonBracket_nullFiliformBracket (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (nullFiliformBracket R n) := isPoissonBracket_zero

/-- For the null-filiform Poisson algebra $\mathcal{P}_0^n$ over $\mathbb{C}$, both $\alpha$ and
$\beta$ equal $\lceil n / 2 \rceil = (n + 1) / 2$. -/
theorem nullFiliform_alpha_eq_beta (n : ℕ) :
    alpha ℂ (nullFiliformBracket ℂ n) = (n + 1) / 2 ∧
      beta ℂ (nullFiliformBracket ℂ n) = (n + 1) / 2 := by
  have hupper : alpha ℂ (nullFiliformBracket ℂ n) ≤ (n + 1) / 2 := by
    refine (alpha_le_alphaA ℂ _).trans ?_
    obtain ⟨A, hA, hfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := NullFiliform ℂ n)
    rw [← hfin]
    have hpre : ∀ x ∈ A, ∀ i : Fin n, i.1 < n / 2 → x.coords i = 0 := fun x hx ↦
      eq_zero_of_shiftMul_self fun i hi ↦ ⟨⟨2 * i.1 + 1, by omega⟩, rfl,
        congrFun (congrArg NullFiliform.coords (hA x hx x hx)) ⟨2 * i.1 + 1, by omega⟩⟩
    refine (finrank_le_of_outside_range_zero (NullFiliform.toPiEquiv ℂ n).toLinearMap
      (fun _ _ ↦ NullFiliform.ext) A (m := n - n / 2)
      (fun j ↦ ⟨n / 2 + j.1, by omega⟩) fun x hx i hi ↦ hpre x hx i ?_).trans (by omega)
    by_contra hge; exact hi ⟨i.1 - n / 2, by omega⟩ (Fin.ext (by dsimp; omega))
  let I : Submodule ℂ (NullFiliform ℂ n) :=
    { carrier := {x | ∀ i : Fin n, i.1 < n / 2 → x.coords i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun r x hx i hi ↦ by simp [hx i hi] }
  have hId : IsIdeal (nullFiliformBracket ℂ n) I :=
    (isIdeal_iff_of_isPoissonBracket (isPoissonBracket_nullFiliformBracket ℂ n)).mpr
      fun x hx y ↦ ⟨fun k hk ↦ shiftMul_eq_zero_of_lt_left (hx ·) hk, by simp [nullFiliformBracket]⟩
  have hAb : IsAbelian (nullFiliformBracket ℂ n) I :=
    isAbelian_iff.mpr fun x hx y hy ↦ ⟨NullFiliform.ext (funext fun k ↦
      shiftMul_eq_zero_of_lt_both (hx ·) (hy ·) (by omega)), by simp [nullFiliformBracket]⟩
  have hdim_ge : (n + 1) / 2 ≤ Module.finrank ℂ I :=
    (show (n + 1) / 2 ≤ n - n / 2 by omega).trans <|
      finrank_span_single_idx_ge (NullFiliform.toPiEquiv ℂ n)
        (fun j : Fin (n - n / 2) ↦ ⟨n / 2 + j.1, by omega⟩)
        (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) I
        fun j i hi ↦ pi_single_apply_eq_zero (by dsimp; omega) 1
  exact alpha_eq_beta_of_bounds hupper (hdim_ge.trans (finrank_le_beta ℂ hId hAb))

/-- Carrier of the filiform associative commutative algebra underlying $\mathcal{P}_{1,1}^n$,
$\mathcal{P}_{1,2}^n$, and $\mathcal{P}_{1,3}^n$, with $e_i \circ e_j = e_{i+j}$ for
$2 \leq i + j \leq n - 1$. -/
@[ext]
structure FiliformAssoc1 (R : Type*) (n : ℕ) where
  /-- Coordinates in the standard basis $e_1, \dots, e_n$. -/
  coords : Fin n → R

namespace FiliformAssoc1

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication coordinate map of `FiliformAssoc1` (`e_i · e_j = e_{i+j}` for `i + j < n`). -/
def mulCoords (x y : Fin n → R) : Fin n → R := fun k ↦
  if k.1 + 1 < n then shiftMul x y k else 0

instance : Zero (FiliformAssoc1 R n) := ⟨⟨0⟩⟩
instance : Add (FiliformAssoc1 R n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (FiliformAssoc1 R n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (FiliformAssoc1 R n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (FiliformAssoc1 R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul ℤ (FiliformAssoc1 R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul R (FiliformAssoc1 R n) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩
instance : Mul (FiliformAssoc1 R n) := ⟨fun x y ↦ ⟨mulCoords x.coords y.coords⟩⟩

@[simp] lemma zero_coords : (0 : FiliformAssoc1 R n).coords = 0 := rfl
@[simp] lemma add_coords (x y : FiliformAssoc1 R n) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : FiliformAssoc1 R n) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : FiliformAssoc1 R n) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : FiliformAssoc1 R n) : (r • x).coords = r • x.coords := rfl

/-- Associativity of `FiliformAssoc1.mulCoords`. -/
lemma mulCoords_assoc (x y z : Fin n → R) (m : Fin n) :
    mulCoords (mulCoords x y) z m = mulCoords x (mulCoords y z) m := by
  rw [show mulCoords (mulCoords x y) z m =
        if m.1 + 1 < n then shiftMul (mulCoords x y) z m else 0 from rfl,
      show mulCoords x (mulCoords y z) m =
        if m.1 + 1 < n then shiftMul x (mulCoords y z) m else 0 from rfl]
  split_ifs with hm
  · have h1 : shiftMul (mulCoords x y) z m = shiftMul (shiftMul x y) z m :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        by_cases hal : a.1 + l.1 + 1 = m.1
        · simp [mulCoords, hal, show a.1 + 1 < n by omega]
        · simp [hal]
    have h2 : shiftMul x (mulCoords y z) m = shiftMul x (shiftMul y z) m :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        by_cases hia : i.1 + a.1 + 1 = m.1
        · simp [mulCoords, hia, show a.1 + 1 < n by omega]
        · simp [hia]
    rw [h1, h2, shiftMul_assoc]
  · rfl

/-- Commutative additive group structure on `FiliformAssoc1`. -/
instance : AddCommGroup (FiliformAssoc1 R n) :=
  Function.Injective.addCommGroup FiliformAssoc1.coords (fun _ _ ↦ FiliformAssoc1.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative associative ring structure on `FiliformAssoc1`. -/
instance : NonUnitalCommRing (FiliformAssoc1 R n) :=
  { (inferInstance : AddCommGroup (FiliformAssoc1 R n)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦ FiliformAssoc1.ext <| funext fun k ↦ by
      change mulCoords x.coords (y.coords + z.coords) k =
        mulCoords x.coords y.coords k + mulCoords x.coords z.coords k
      simp only [mulCoords]; split_ifs
      · exact shiftMul_add_right x.coords y.coords z.coords k
      · simp
    right_distrib := fun x y z ↦ FiliformAssoc1.ext <| funext fun k ↦ by
      change mulCoords (x.coords + y.coords) z.coords k =
        mulCoords x.coords z.coords k + mulCoords y.coords z.coords k
      simp only [mulCoords]; split_ifs
      · exact shiftMul_add_left x.coords y.coords z.coords k
      · simp
    zero_mul := fun x ↦ FiliformAssoc1.ext <| funext fun k ↦ by
      change mulCoords 0 x.coords k = 0; simp only [mulCoords]; split_ifs
      · exact shiftMul_zero_left x.coords k
      · rfl
    mul_zero := fun x ↦ FiliformAssoc1.ext <| funext fun k ↦ by
      change mulCoords x.coords 0 k = 0; simp only [mulCoords]; split_ifs
      · exact shiftMul_zero_right x.coords k
      · rfl
    mul_assoc := fun x y z ↦
      FiliformAssoc1.ext (funext (mulCoords_assoc x.coords y.coords z.coords))
    mul_comm := fun x y ↦ FiliformAssoc1.ext <| funext fun k ↦ by
      change mulCoords x.coords y.coords k = mulCoords y.coords x.coords k
      simp only [mulCoords]; rw [shiftMul_comm] }

/-- `R`-module structure on `FiliformAssoc1`. -/
instance : Module R (FiliformAssoc1 R n) :=
  Function.Injective.module R
    { toFun := FiliformAssoc1.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ FiliformAssoc1.ext) (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `FiliformAssoc1`. -/
instance : IsScalarTower R (FiliformAssoc1 R n) (FiliformAssoc1 R n) where
  smul_assoc r x y := FiliformAssoc1.ext <| funext fun k ↦ by
    change mulCoords (r • x.coords) y.coords k = r * mulCoords x.coords y.coords k
    simp only [mulCoords]; split_ifs
    · exact shiftMul_smul_left r x.coords y.coords k
    · simp

end CommRing

/-- Canonical `R`-linear equivalence between `FiliformAssoc1 R n` and `Fin n → R`. -/
def toPiEquiv (R : Type*) [CommRing R] (n : ℕ) : FiliformAssoc1 R n ≃ₗ[R] (Fin n → R) where
  toFun := FiliformAssoc1.coords
  invFun := FiliformAssoc1.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toPiEquiv_apply {R : Type*} [CommRing R] {n : ℕ} (x : FiliformAssoc1 R n) :
    toPiEquiv R n x = x.coords := rfl

@[simp] lemma toPiEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    (toPiEquiv R n).symm f = ⟨f⟩ := rfl

section Field

variable (K : Type*) [Field K] (n : ℕ)

/-- `FiliformAssoc1 K n` is finite-dimensional over `K`. -/
instance : FiniteDimensional K (FiliformAssoc1 K n) := (toPiEquiv K n).symm.finiteDimensional

/-- The dimension of `FiliformAssoc1 K n` over `K` is $n$. -/
@[simp]
theorem finrank_filiformAssoc1 : Module.finrank K (FiliformAssoc1 K n) = n :=
  (toPiEquiv K n).finrank_eq.trans (Module.finrank_fin_fun K)

end Field

end FiliformAssoc1

/-- Zero Poisson bracket on `FiliformAssoc1 R n`, defining $\mathcal{P}_{1,1}^n$. -/
def filiformBracket11 (R : Type*) [CommRing R] (n : ℕ) :
    FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n := 0

/-- Poisson bracket $[e_1, e_n] = e_n$ on `FiliformAssoc1 R n` ($n \geq 2$), defining
$\mathcal{P}_{1,2}^n$. -/
def filiformBracket12 (R : Type*) [CommRing R] (n : ℕ) :
    FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n :=
  if h : 2 ≤ n then
    rankOneBracket (FiliformAssoc1.toPiEquiv R n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
  else 0

/-- Poisson bracket $[e_1, e_n] = e_{n-1}$ on `FiliformAssoc1 R n` ($n \geq 3$), defining
$\mathcal{P}_{1,3}^n$. -/
def filiformBracket13 (R : Type*) [CommRing R] (n : ℕ) :
    FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n →ₗ[R] FiliformAssoc1 R n :=
  if h : 3 ≤ n then
    rankOneBracket (FiliformAssoc1.toPiEquiv R n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  else 0

/-- `filiformBracket11 R n` is a Poisson bracket on `FiliformAssoc1 R n`. -/
theorem isPoissonBracket_filiformBracket11 (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (filiformBracket11 R n) := isPoissonBracket_zero

private lemma isPoissonBracket_filiform1_rankOne {R : Type*} [CommRing R] {n : ℕ} (h : 2 ≤ n)
    {c : Fin n} (hc0 : c.1 ≠ 0) (hcb : n - 2 ≤ c.1) :
    IsPoissonBracket
      (rankOneBracket (FiliformAssoc1.toPiEquiv R n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ c) := by
  refine isPoissonBracket_rankOneBracket _ (by intro heq; exact hc0 (congrArg Fin.val heq))
    (fun x y ↦ ⟨?_, ?_⟩) (fun r y ↦ FiliformAssoc1.ext <| funext fun k ↦ ?_)
  · change FiliformAssoc1.mulCoords x.coords y.coords ⟨0, _⟩ = 0
    simp only [FiliformAssoc1.mulCoords]
    have hlt : (⟨0, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
    simp only [hlt, ↓reduceIte]; exact shiftMul_zero_coord (by omega) x.coords y.coords
  · change FiliformAssoc1.mulCoords x.coords y.coords ⟨n - 1, _⟩ = 0
    simp only [FiliformAssoc1.mulCoords]
    simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by dsimp; omega]
  · change FiliformAssoc1.mulCoords (r • Pi.single c 1) y.coords k = 0
    simp only [FiliformAssoc1.mulCoords]; split_ifs with hk
    · exact shiftMul_single_ge_eq_zero r hcb hk y.coords
    · rfl

/-- `filiformBracket12 R n` is a Poisson bracket on `FiliformAssoc1 R n`. -/
theorem isPoissonBracket_filiformBracket12 (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (filiformBracket12 R n) := by
  unfold filiformBracket12; split_ifs with h
  · exact isPoissonBracket_filiform1_rankOne (c := ⟨n - 1, by omega⟩) h
      (by dsimp; omega) (by dsimp; omega)
  · exact isPoissonBracket_zero

/-- `filiformBracket13 R n` is a Poisson bracket on `FiliformAssoc1 R n`. -/
theorem isPoissonBracket_filiformBracket13 (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (filiformBracket13 R n) := by
  unfold filiformBracket13; split_ifs with h
  · exact isPoissonBracket_filiform1_rankOne (c := ⟨n - 2, by omega⟩) (by omega)
      (by dsimp; omega) (by dsimp; omega)
  · exact isPoissonBracket_zero

section FiliformAssoc1Invariants

private lemma filiformAssoc1_alphaA_le {n : ℕ} (hn : 1 ≤ n) :
    alphaA ℂ (FiliformAssoc1 ℂ n) ≤ (n + 2) / 2 := by
  obtain ⟨A, hA, hfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := FiliformAssoc1 ℂ n)
  rw [← hfin]
  have hpre : ∀ x ∈ A, ∀ i : Fin n, i.1 < (n - 1) / 2 → x.coords i = 0 := fun x hx ↦
    eq_zero_of_shiftMul_self fun i hi ↦ by
      refine ⟨⟨2 * i.1 + 1, by omega⟩, rfl, ?_⟩
      have h0 : (x * x).coords ⟨2 * i.1 + 1, by omega⟩ = 0 :=
        congrFun (congrArg FiliformAssoc1.coords (hA x hx x hx)) _
      change FiliformAssoc1.mulCoords x.coords x.coords ⟨2 * i.1 + 1, by omega⟩ = 0 at h0
      simp only [FiliformAssoc1.mulCoords] at h0
      have hlt : (⟨2 * i.1 + 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      simpa [hlt] using h0
  refine (finrank_le_of_outside_range_zero (FiliformAssoc1.toPiEquiv ℂ n).toLinearMap
    (fun _ _ ↦ FiliformAssoc1.ext) A (m := n - (n - 1) / 2)
    (fun j ↦ ⟨(n - 1) / 2 + j.1, by omega⟩) fun x hx i hi ↦ hpre x hx i ?_).trans (by omega)
  by_contra hge; exact hi ⟨i.1 - (n - 1) / 2, by omega⟩ (Fin.ext (by dsimp; omega))

private def filiform1Ideal (n : ℕ) : Submodule ℂ (FiliformAssoc1 ℂ n) where
  carrier := {x | ∀ i : Fin n, i.1 < (n - 1) / 2 → x.coords i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' r x hx i hi := by simp [hx i hi]

private lemma filiform1Ideal_assoc {n : ℕ} :
    IsAssocIdeal (filiform1Ideal n) ∧ IsAssocAbelian (filiform1Ideal n) := by
  refine ⟨fun x hx y k hk ↦ ?_, fun x hx y hy ↦ FiliformAssoc1.ext <| funext fun k ↦ ?_⟩
  · change FiliformAssoc1.mulCoords x.coords y.coords k = 0
    simp only [FiliformAssoc1.mulCoords]; split_ifs
    · exact shiftMul_eq_zero_of_lt_left (hx ·) hk
    · rfl
  · change FiliformAssoc1.mulCoords x.coords y.coords k = 0
    simp only [FiliformAssoc1.mulCoords]; split_ifs with hk
    · exact shiftMul_eq_zero_of_lt_both (hx ·) (hy ·) (by omega)
    · rfl

private lemma finrank_filiform1Ideal_ge {n : ℕ} (hn : 1 ≤ n) :
    (n + 2) / 2 ≤ Module.finrank ℂ (filiform1Ideal n) :=
  (show (n + 2) / 2 ≤ n - (n - 1) / 2 by omega).trans <|
    finrank_span_single_idx_ge (FiliformAssoc1.toPiEquiv ℂ n)
      (fun j : Fin (n - (n - 1) / 2) ↦ ⟨(n - 1) / 2 + j.1, by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (filiform1Ideal n) fun j i hi ↦ pi_single_apply_eq_zero (by dsimp; omega) 1

private lemma filiform1_rankOne_alpha_eq_beta {n : ℕ} (hn : 3 ≤ n) {c : Fin n}
    (hc : (n - 1) / 2 ≤ c.1)
    {B : FiliformAssoc1 ℂ n →ₗ[ℂ] FiliformAssoc1 ℂ n →ₗ[ℂ] FiliformAssoc1 ℂ n}
    (hPB : IsPoissonBracket B)
    (hBeq : B = rankOneBracket (FiliformAssoc1.toPiEquiv ℂ n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ c) :
    alpha ℂ B = (n + 2) / 2 ∧ beta ℂ B = (n + 2) / 2 := by
  have hup := (alpha_le_alphaA ℂ B).trans (filiformAssoc1_alphaA_le (by omega))
  obtain ⟨hAssId, hAssAb⟩ := filiform1Ideal_assoc (n := n)
  have hId : IsIdeal B (filiform1Ideal n) := (isIdeal_iff_of_isPoissonBracket hPB).mpr
    fun x _ y ↦ ⟨hAssId x (by assumption) y, fun i hi ↦ by
      have hne : i ≠ c := fun h ↦ by have := congrArg Fin.val h; omega
      simp [hBeq, rankOneBracket, Pi.single_eq_of_ne hne]⟩
  have hAb : IsAbelian B (filiform1Ideal n) := isAbelian_iff.mpr fun x hx y hy ↦
    ⟨hAssAb x hx y hy, by
      have hx0 : x.coords ⟨0, by omega⟩ = 0 := hx ⟨0, by omega⟩ (by dsimp; omega)
      have hy0 : y.coords ⟨0, by omega⟩ = 0 := hy ⟨0, by omega⟩ (by dsimp; omega)
      simp [hBeq, rankOneBracket, hx0, hy0]⟩
  exact alpha_eq_beta_of_bounds hup
    ((finrank_filiform1Ideal_ge (by omega)).trans (finrank_le_beta ℂ hId hAb))

/-- For $\mathcal{P}_{1,1}^n$ ($n \geq 1$) over $\mathbb{C}$, both $\alpha$ and $\beta$ equal
$\lceil (n + 1) / 2 \rceil = (n + 2) / 2$. -/
theorem filiform11_alpha_eq_beta {n : ℕ} (hn : 1 ≤ n) :
    alpha ℂ (filiformBracket11 ℂ n) = (n + 2) / 2 ∧
      beta ℂ (filiformBracket11 ℂ n) = (n + 2) / 2 := by
  have hup := (alpha_le_alphaA ℂ (filiformBracket11 ℂ n)).trans (filiformAssoc1_alphaA_le hn)
  obtain ⟨hAssId, hAssAb⟩ := filiform1Ideal_assoc (n := n)
  have hId : IsIdeal (filiformBracket11 ℂ n) (filiform1Ideal n) :=
    (isIdeal_iff_of_isPoissonBracket (isPoissonBracket_filiformBracket11 ℂ n)).mpr
      fun x hx y ↦ ⟨hAssId x hx y, by simp [filiformBracket11]⟩
  have hAb : IsAbelian (filiformBracket11 ℂ n) (filiform1Ideal n) :=
    isAbelian_iff.mpr fun x hx y hy ↦ ⟨hAssAb x hx y hy, by simp [filiformBracket11]⟩
  exact alpha_eq_beta_of_bounds hup
    ((finrank_filiform1Ideal_ge hn).trans (finrank_le_beta ℂ hId hAb))

/-- For $\mathcal{P}_{1,2}^n$ ($n \geq 3$) over $\mathbb{C}$, both $\alpha$ and $\beta$ equal
$\lceil (n + 1) / 2 \rceil = (n + 2) / 2$. -/
theorem filiform12_alpha_eq_beta {n : ℕ} (hn : 3 ≤ n) :
    alpha ℂ (filiformBracket12 ℂ n) = (n + 2) / 2 ∧
      beta ℂ (filiformBracket12 ℂ n) = (n + 2) / 2 :=
  filiform1_rankOne_alpha_eq_beta hn (c := ⟨n - 1, by omega⟩) (by dsimp; omega)
    (isPoissonBracket_filiformBracket12 ℂ n)
    (by unfold filiformBracket12; simp only [show 2 ≤ n by omega, ↓reduceDIte])

/-- For $\mathcal{P}_{1,3}^n$ ($n \geq 3$) over $\mathbb{C}$, both $\alpha$ and $\beta$ equal
$\lceil (n + 1) / 2 \rceil = (n + 2) / 2$. -/
theorem filiform13_alpha_eq_beta {n : ℕ} (hn : 3 ≤ n) :
    alpha ℂ (filiformBracket13 ℂ n) = (n + 2) / 2 ∧
      beta ℂ (filiformBracket13 ℂ n) = (n + 2) / 2 :=
  filiform1_rankOne_alpha_eq_beta hn (c := ⟨n - 2, by omega⟩) (by dsimp; omega)
    (isPoissonBracket_filiformBracket13 ℂ n)
    (by unfold filiformBracket13; simp only [hn, ↓reduceDIte])

end FiliformAssoc1Invariants

/-- Carrier of the second filiform associative commutative algebra underlying
$\mathcal{P}_{1,4}^n$ and $\mathcal{P}_{1,5}^n$, with $e_i \circ e_j = e_{i+j}$
($2 \leq i + j \leq n - 1$) and $e_n \circ e_n = e_{n-1}$. -/
@[ext]
structure FiliformAssoc2 (R : Type*) (n : ℕ) where
  /-- Coordinates in the standard basis $e_1, \dots, e_n$. -/
  coords : Fin n → R

namespace FiliformAssoc2

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication coordinate map of `FiliformAssoc2` (`e_i · e_j = e_{i+j}` and
`e_n · e_n = e_{n-1}`). -/
def mulCoords (x y : Fin n → R) : Fin n → R := fun k ↦
  (if k.1 + 1 < n then shiftMul x y k else 0) +
    if _ : k.1 + 2 = n then x ⟨n - 1, by omega⟩ * y ⟨n - 1, by omega⟩ else 0

instance : Zero (FiliformAssoc2 R n) := ⟨⟨0⟩⟩
instance : Add (FiliformAssoc2 R n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (FiliformAssoc2 R n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (FiliformAssoc2 R n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (FiliformAssoc2 R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul ℤ (FiliformAssoc2 R n) := ⟨fun k x ↦ ⟨k • x.coords⟩⟩
instance : SMul R (FiliformAssoc2 R n) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩
instance : Mul (FiliformAssoc2 R n) := ⟨fun x y ↦ ⟨mulCoords x.coords y.coords⟩⟩

@[simp] lemma zero_coords : (0 : FiliformAssoc2 R n).coords = 0 := rfl
@[simp] lemma add_coords (x y : FiliformAssoc2 R n) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : FiliformAssoc2 R n) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : FiliformAssoc2 R n) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : FiliformAssoc2 R n) : (r • x).coords = r • x.coords := rfl

private lemma mulCoords_top_zero (x y : Fin n → R) {m : Fin n} (hm : m.1 + 2 = n) :
    mulCoords x y ⟨n - 1, by omega⟩ = 0 := by
  have h1 : ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) := by dsimp; omega
  have h2 : ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 2 = n) := by dsimp; omega
  simp [mulCoords, h1, h2]

/-- Associativity of `FiliformAssoc2.mulCoords`. -/
lemma mulCoords_assoc (x y z : Fin n → R) (m : Fin n) :
    mulCoords (mulCoords x y) z m = mulCoords x (mulCoords y z) m := by
  have hlhs : mulCoords (mulCoords x y) z m =
      FiliformAssoc1.mulCoords (FiliformAssoc1.mulCoords x y) z m := by
    have h2 : (if h : m.1 + 2 = n then
        mulCoords x y ⟨n - 1, by omega⟩ * z ⟨n - 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [mulCoords_top_zero x y hm, zero_mul]
      · rfl
    rw [show mulCoords (mulCoords x y) z m =
      (if m.1 + 1 < n then shiftMul (mulCoords x y) z m else 0) +
        (if h : m.1 + 2 = n then mulCoords x y ⟨n - 1, by omega⟩ * z ⟨n - 1, by omega⟩ else 0)
      from rfl, h2, add_zero]
    simp only [FiliformAssoc1.mulCoords]; split_ifs with hm
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hal : a.1 + l.1 + 1 = m.1
      · simp only [hal, ↓reduceIte, mulCoords, show ¬ (a.1 + 2 = n) by omega, ↓reduceDIte,
          add_zero]; rfl
      · simp only [hal, ↓reduceIte]
    · rfl
  have hrhs : mulCoords x (mulCoords y z) m =
      FiliformAssoc1.mulCoords x (FiliformAssoc1.mulCoords y z) m := by
    have h2 : (if h : m.1 + 2 = n then
        x ⟨n - 1, by omega⟩ * mulCoords y z ⟨n - 1, by omega⟩ else 0) = 0 := by
      split_ifs with hm
      · rw [mulCoords_top_zero y z hm, mul_zero]
      · rfl
    rw [show mulCoords x (mulCoords y z) m =
      (if m.1 + 1 < n then shiftMul x (mulCoords y z) m else 0) +
        (if h : m.1 + 2 = n then x ⟨n - 1, by omega⟩ * mulCoords y z ⟨n - 1, by omega⟩ else 0)
      from rfl, h2, add_zero]
    simp only [FiliformAssoc1.mulCoords]; split_ifs with hm
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hia : i.1 + a.1 + 1 = m.1
      · simp only [hia, ↓reduceIte, mulCoords, show ¬ (a.1 + 2 = n) by omega, ↓reduceDIte,
          add_zero]; rfl
      · simp only [hia, ↓reduceIte]
    · rfl
  rw [hlhs, hrhs, FiliformAssoc1.mulCoords_assoc]

/-- Commutative additive group structure on `FiliformAssoc2`. -/
instance : AddCommGroup (FiliformAssoc2 R n) :=
  Function.Injective.addCommGroup FiliformAssoc2.coords (fun _ _ ↦ FiliformAssoc2.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative associative ring structure on `FiliformAssoc2`. -/
instance : NonUnitalCommRing (FiliformAssoc2 R n) :=
  { (inferInstance : AddCommGroup (FiliformAssoc2 R n)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦ FiliformAssoc2.ext <| funext fun k ↦ by
      change mulCoords x.coords (y.coords + z.coords) k =
        mulCoords x.coords y.coords k + mulCoords x.coords z.coords k
      simp only [mulCoords, Pi.add_apply]; split_ifs
      · rw [shiftMul_add_right]; ring
      · rw [shiftMul_add_right]; ring
      · ring
      · simp
    right_distrib := fun x y z ↦ FiliformAssoc2.ext <| funext fun k ↦ by
      change mulCoords (x.coords + y.coords) z.coords k =
        mulCoords x.coords z.coords k + mulCoords y.coords z.coords k
      simp only [mulCoords, Pi.add_apply]; split_ifs
      · rw [shiftMul_add_left]; ring
      · rw [shiftMul_add_left]; ring
      · ring
      · simp
    zero_mul := fun x ↦ FiliformAssoc2.ext <| funext fun k ↦ by
      change mulCoords 0 x.coords k = 0
      simp only [mulCoords, Pi.zero_apply, zero_mul]; split_ifs <;> simp [shiftMul_zero_left]
    mul_zero := fun x ↦ FiliformAssoc2.ext <| funext fun k ↦ by
      change mulCoords x.coords 0 k = 0
      simp only [mulCoords, Pi.zero_apply, mul_zero]; split_ifs <;> simp [shiftMul_zero_right]
    mul_assoc := fun x y z ↦
      FiliformAssoc2.ext (funext (mulCoords_assoc x.coords y.coords z.coords))
    mul_comm := fun x y ↦ FiliformAssoc2.ext <| funext fun k ↦ by
      change mulCoords x.coords y.coords k = mulCoords y.coords x.coords k
      simp only [mulCoords]; rw [shiftMul_comm]; split_ifs <;> ring }

/-- `R`-module structure on `FiliformAssoc2`. -/
instance : Module R (FiliformAssoc2 R n) :=
  Function.Injective.module R
    { toFun := FiliformAssoc2.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ FiliformAssoc2.ext) (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `FiliformAssoc2`. -/
instance : IsScalarTower R (FiliformAssoc2 R n) (FiliformAssoc2 R n) where
  smul_assoc r x y := FiliformAssoc2.ext <| funext fun k ↦ by
    change mulCoords (r • x.coords) y.coords k = r * mulCoords x.coords y.coords k
    simp only [mulCoords, Pi.smul_apply, smul_eq_mul]; split_ifs
    · rw [shiftMul_smul_left]; ring
    · rw [shiftMul_smul_left]; ring
    · ring
    · ring

private lemma span_basis_eq_top :
    Submodule.span R (Set.range fun i : Fin n ↦ (⟨Pi.single i 1⟩ : FiliformAssoc2 R n)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro x
  have hx : x = ∑ i : Fin n, x.coords i • (⟨Pi.single i 1⟩ : FiliformAssoc2 R n) := by
    ext k
    let φ : FiliformAssoc2 R n →+ (Fin n → R) :=
      { toFun := FiliformAssoc2.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change x.coords k = φ (∑ i : Fin n, x.coords i • (⟨Pi.single i 1⟩ : FiliformAssoc2 R n)) k
    rw [map_sum]; simp [φ, Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end CommRing

/-- Canonical `R`-linear equivalence between `FiliformAssoc2 R n` and `Fin n → R`. -/
def toPiEquiv (R : Type*) [CommRing R] (n : ℕ) : FiliformAssoc2 R n ≃ₗ[R] (Fin n → R) where
  toFun := FiliformAssoc2.coords
  invFun := FiliformAssoc2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toPiEquiv_apply {R : Type*} [CommRing R] {n : ℕ} (x : FiliformAssoc2 R n) :
    toPiEquiv R n x = x.coords := rfl

@[simp] lemma toPiEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    (toPiEquiv R n).symm f = ⟨f⟩ := rfl

section Field

variable (K : Type*) [Field K] (n : ℕ)

/-- `FiliformAssoc2 K n` is finite-dimensional over `K`. -/
instance : FiniteDimensional K (FiliformAssoc2 K n) := (toPiEquiv K n).symm.finiteDimensional

/-- The dimension of `FiliformAssoc2 K n` over `K` is $n$. -/
@[simp]
theorem finrank_filiformAssoc2 : Module.finrank K (FiliformAssoc2 K n) = n :=
  (toPiEquiv K n).finrank_eq.trans (Module.finrank_fin_fun K)

end Field

end FiliformAssoc2

/-- Zero Poisson bracket on `FiliformAssoc2 R n`, defining $\mathcal{P}_{1,4}^n$. -/
def filiformBracket14 (R : Type*) [CommRing R] (n : ℕ) :
    FiliformAssoc2 R n →ₗ[R] FiliformAssoc2 R n →ₗ[R] FiliformAssoc2 R n := 0

/-- Poisson bracket $[e_1, e_n] = e_{n-1}$ on `FiliformAssoc2 R n` ($n \geq 3$), defining
$\mathcal{P}_{1,5}^n$. -/
def filiformBracket15 (R : Type*) [CommRing R] (n : ℕ) :
    FiliformAssoc2 R n →ₗ[R] FiliformAssoc2 R n →ₗ[R] FiliformAssoc2 R n :=
  if h : 3 ≤ n then
    rankOneBracket (FiliformAssoc2.toPiEquiv R n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  else 0

/-- `filiformBracket14 R n` is a Poisson bracket on `FiliformAssoc2 R n`. -/
theorem isPoissonBracket_filiformBracket14 (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (filiformBracket14 R n) := isPoissonBracket_zero

/-- `filiformBracket15 R n` is a Poisson bracket on `FiliformAssoc2 R n`. -/
theorem isPoissonBracket_filiformBracket15 (R : Type*) [CommRing R] (n : ℕ) :
    IsPoissonBracket (filiformBracket15 R n) := by
  unfold filiformBracket15; split_ifs with h
  · refine isPoissonBracket_rankOneBracket _
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (fun x y ↦ ⟨?_, ?_⟩) (fun r y ↦ FiliformAssoc2.ext <| funext fun k ↦ ?_)
    · rw [FiliformAssoc2.toPiEquiv_apply,
        show (x * y).coords = FiliformAssoc2.mulCoords x.coords y.coords from rfl]
      simp only [FiliformAssoc2.mulCoords,
        show (⟨0, by omega⟩ : Fin n).1 + 1 < n by dsimp; omega, ↓reduceIte,
        show ¬ ((⟨0, by omega⟩ : Fin n).1 + 2 = n) by dsimp; omega, ↓reduceDIte,
        shiftMul_zero_coord (by omega : 0 < n), add_zero]
    · rw [FiliformAssoc2.toPiEquiv_apply,
        show (x * y).coords = FiliformAssoc2.mulCoords x.coords y.coords from rfl]
      simp only [FiliformAssoc2.mulCoords,
        show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by dsimp; omega, ↓reduceIte,
        show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 2 = n) by dsimp; omega, ↓reduceDIte, add_zero]
    · rw [show ∀ a b : FiliformAssoc2 R n,
        (a * b).coords = FiliformAssoc2.mulCoords a.coords b.coords from fun _ _ ↦ rfl]
      simp only [FiliformAssoc2.smul_coords, FiliformAssoc2.toPiEquiv_symm_apply,
        FiliformAssoc2.mulCoords]
      have htop : (r • (Pi.single (⟨n - 2, by omega⟩ : Fin n) (1 : R))) ⟨n - 1, by omega⟩ = 0 := by
        simp [pi_single_apply_eq_zero (n := n) (a := ⟨n - 2, by omega⟩)
          (b := ⟨n - 1, by omega⟩) (by dsimp; omega) (1 : R)]
      split_ifs with h1 h2
      · rw [htop, zero_mul, add_zero]
        exact shiftMul_single_ge_eq_zero r (c := ⟨n - 2, by omega⟩) (by dsimp; omega) h1 y.coords
      · rw [add_zero]
        exact shiftMul_single_ge_eq_zero r (c := ⟨n - 2, by omega⟩) (by dsimp; omega) h1 y.coords
      · rw [htop, zero_mul, add_zero]; rfl
      · simp
  · exact isPoissonBracket_zero

section FiliformAssoc2Invariants

private lemma filiformAssoc2_alphaA_le {n : ℕ} (hn : 3 ≤ n) :
    alphaA ℂ (FiliformAssoc2 ℂ n) ≤ (n + 1) / 2 := by
  obtain ⟨A, hA, hfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := FiliformAssoc2 ℂ n)
  rw [← hfin]
  have hpre : ∀ x ∈ A, ∀ i : Fin n, i.1 < (n - 2) / 2 → x.coords i = 0 := fun x hx ↦
    eq_zero_of_shiftMul_self fun i hi ↦ by
      refine ⟨⟨2 * i.1 + 1, by omega⟩, rfl, ?_⟩
      have h0 : (x * x).coords ⟨2 * i.1 + 1, by omega⟩ = 0 :=
        congrFun (congrArg FiliformAssoc2.coords (hA x hx x hx)) _
      change FiliformAssoc2.mulCoords x.coords x.coords ⟨2 * i.1 + 1, by omega⟩ = 0 at h0
      simp only [FiliformAssoc2.mulCoords] at h0
      have hlt : (⟨2 * i.1 + 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      have hne : ¬ ((⟨2 * i.1 + 1, by omega⟩ : Fin n).1 + 2 = n) := by dsimp; omega
      simpa [hlt, hne] using h0
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have htop : ∀ x ∈ A, x.coords ⟨2 * m - 1, by omega⟩ = 0 := fun x hx ↦ by
      have h0 : (x * x).coords ⟨2 * m - 2, by omega⟩ = 0 :=
        congrFun (congrArg FiliformAssoc2.coords (hA x hx x hx)) _
      change FiliformAssoc2.mulCoords x.coords x.coords ⟨2 * m - 2, by omega⟩ = 0 at h0
      simp only [FiliformAssoc2.mulCoords] at h0
      have hlt : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)).1 + 1 < 2 * m := by dsimp; omega
      have heq : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)).1 + 2 = 2 * m := by dsimp; omega
      have hsh : shiftMul x.coords x.coords ⟨2 * m - 2, by omega⟩ = 0 :=
        shiftMul_eq_zero_of_lt_both (hpre x hx ·) (hpre x hx ·) (by dsimp; omega)
      simp only [hlt, ↓reduceIte, heq, ↓reduceDIte, hsh, zero_add] at h0
      exact mul_self_eq_zero.mp h0
    refine (finrank_le_of_outside_range_zero (FiliformAssoc2.toPiEquiv ℂ (2 * m)).toLinearMap
      (fun _ _ ↦ FiliformAssoc2.ext) A (m := m) (fun j ↦ ⟨m - 1 + j.1, by omega⟩)
      fun x hx i hi ↦ ?_).trans (by omega)
    by_cases hlt : i.1 < m - 1
    · exact hpre x hx i (by omega)
    · by_cases htop_i : i.1 = 2 * m - 1
      · exact (Fin.ext htop_i : i = ⟨2 * m - 1, by omega⟩) ▸ htop x hx
      · exfalso; exact hi ⟨i.1 - (m - 1), by omega⟩ (Fin.ext (by dsimp; omega))
  · have hm : 1 ≤ m := by omega
    let pairProj : FiliformAssoc2 ℂ (2 * m + 1) →ₗ[ℂ] ℂ × ℂ :=
      { toFun := fun x ↦ (x.coords ⟨m - 1, by omega⟩, x.coords ⟨2 * m, by omega⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [finrank_eq_finrank_map_add_inf_ker A pairProj]
    have hmap : Module.finrank ℂ (A.map pairProj) ≤ 1 := by
      by_contra hgt
      have htop : A.map pairProj = ⊤ := Submodule.eq_top_of_finrank_eq
        ((le_antisymm (by omega : 2 ≤ Module.finrank ℂ (A.map pairProj))
          ((Submodule.finrank_le _).trans (by simp [Module.finrank_prod]))).symm.trans
          (by simp [Module.finrank_prod]))
      rcases Submodule.mem_map.mp (htop ▸ Submodule.mem_top : ((1 : ℂ), (0 : ℂ)) ∈ _) with
        ⟨x, hx, hpx⟩
      have hx1 : x.coords ⟨m - 1, by omega⟩ = 1 := congrArg Prod.fst hpx
      have hx2 : x.coords ⟨2 * m, by omega⟩ = 0 := congrArg Prod.snd hpx
      have h0 : (x * x).coords ⟨2 * m - 1, by omega⟩ = 0 :=
        congrFun (congrArg FiliformAssoc2.coords (hA x hx x hx)) _
      change FiliformAssoc2.mulCoords x.coords x.coords ⟨2 * m - 1, by omega⟩ = 0 at h0
      simp only [FiliformAssoc2.mulCoords] at h0
      have hsh : shiftMul x.coords x.coords ⟨2 * m - 1, by omega⟩ =
          x.coords ⟨m - 1, by omega⟩ * x.coords ⟨m - 1, by omega⟩ := by
        simp only [shiftMul]; rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · simp [show (⟨m - 1, by omega⟩ : Fin (2 * m + 1)).1 +
              (⟨m - 1, by omega⟩ : Fin (2 * m + 1)).1 + 1 = 2 * m - 1 by dsimp; omega]
          · intro b _ hb; have hbv : b.1 ≠ m - 1 := fun hv ↦ hb (Fin.ext hv)
            simp [show ¬ ((⟨m - 1, by omega⟩ : Fin (2 * m + 1)).1 + b.1 + 1 = 2 * m - 1) by
              dsimp; omega]
          · intro hmem'; exact absurd (Finset.mem_univ _) hmem'
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hab : a.1 + b.1 + 1 = 2 * m - 1
          · have hav : a.1 ≠ m - 1 := fun hv ↦ ha (Fin.ext hv)
            by_cases hal : a.1 < m - 1
            · simp [hab, hpre x hx a (by omega)]
            · simp [hab, hpre x hx b (by omega)]
          · simp [hab]
        · intro hmem'; exact absurd (Finset.mem_univ _) hmem'
      simp only [show (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)).1 + 1 < 2 * m + 1 by dsimp; omega,
        ↓reduceIte, show (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)).1 + 2 = 2 * m + 1 by
          dsimp; omega, ↓reduceDIte, hsh,
        show (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ from
          Fin.ext rfl, hx1, hx2, mul_one, mul_zero, add_zero, one_ne_zero] at h0
    have hker : Module.finrank ℂ ↥(A ⊓ LinearMap.ker pairProj) ≤ m := by
      refine finrank_le_of_outside_range_zero (FiliformAssoc2.toPiEquiv ℂ (2 * m + 1)).toLinearMap
        (fun _ _ ↦ FiliformAssoc2.ext) (A ⊓ LinearMap.ker pairProj) (m := m)
        (fun j ↦ ⟨m + j.1, by omega⟩) fun x hx i hi ↦ ?_
      have hpk : pairProj x = (0, 0) := LinearMap.mem_ker.mp hx.2
      by_cases hlt : i.1 < m - 1
      · exact hpre x hx.1 i (by omega)
      · by_cases heqm : i.1 = m - 1
        · exact (Fin.ext heqm : i = ⟨m - 1, by omega⟩) ▸ congrArg Prod.fst hpk
        · by_cases htop_i : i.1 = 2 * m
          · exact (Fin.ext htop_i : i = ⟨2 * m, by omega⟩) ▸ congrArg Prod.snd hpk
          · exfalso; exact hi ⟨i.1 - m, by omega⟩ (Fin.ext (by dsimp; omega))
    omega

private lemma f2_eVec_mul_top {n : ℕ} (hn : 2 ≤ n) (p : Fin n) (hp : p.1 + 1 < n) :
    (⟨Pi.single p (1 : ℂ)⟩ : FiliformAssoc2 ℂ n) * ⟨Pi.single ⟨n - 1, by omega⟩ (1 : ℂ)⟩ = 0 := by
  ext k
  change FiliformAssoc2.mulCoords (Pi.single p (1 : ℂ))
    (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ)) k = 0
  simp only [FiliformAssoc2.mulCoords]
  have hp_ne : p.1 ≠ (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp; omega
  have h2z : (if _ : k.1 + 2 = n then (Pi.single p (1 : ℂ) : Fin n → ℂ) ⟨n - 1, by omega⟩ *
      (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ) : Fin n → ℂ) ⟨n - 1, by omega⟩ else 0) = 0 := by
    split_ifs <;> simp [pi_single_apply_eq_zero (n := n) hp_ne (1 : ℂ)]
  rw [h2z, add_zero]; split_ifs with hk
  · rw [shiftMul_single_single]
    simp [show ¬ (p.1 + (⟨n - 1, by omega⟩ : Fin n).1 + 1 = k.1) by dsimp; omega]
  · rfl

private lemma f2_eVec_top_sq {n : ℕ} (hn : 2 ≤ n) :
    (⟨Pi.single ⟨n - 1, by omega⟩ (1 : ℂ)⟩ : FiliformAssoc2 ℂ n) *
      ⟨Pi.single ⟨n - 1, by omega⟩ (1 : ℂ)⟩ = ⟨Pi.single ⟨n - 2, by omega⟩ (1 : ℂ)⟩ := by
  ext k
  change FiliformAssoc2.mulCoords (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ))
    (Pi.single ⟨n - 1, by omega⟩ (1 : ℂ)) k =
    (⟨Pi.single ⟨n - 2, by omega⟩ (1 : ℂ)⟩ : FiliformAssoc2 ℂ n).coords k
  simp only [FiliformAssoc2.mulCoords]
  have hsh : (if k.1 + 1 < n then shiftMul (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single ⟨n - 1, by omega⟩ 1) k else 0) = 0 := by
    split_ifs with hk
    · rw [shiftMul_single_single]
      simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 +
        (⟨n - 1, by omega⟩ : Fin n).1 + 1 = k.1) by dsimp; omega]
    · rfl
  rw [hsh, zero_add]
  by_cases hk2 : k.1 + 2 = n
  · have hkeq : k = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkeq]; simp [show (⟨n - 2, by omega⟩ : Fin n).1 + 2 = n by dsimp; omega]
  · simp [hk2, pi_single_apply_eq_zero (n := n) (a := ⟨n - 2, by omega⟩) (b := k)
      (by dsimp; omega) (1 : ℂ)]

private lemma f2_eVec_mul_lt {n : ℕ} (p q : Fin n) (hp : p.1 + 1 < n) (hq : q.1 + 1 < n) :
    (⟨Pi.single p (1 : ℂ)⟩ : FiliformAssoc2 ℂ n) * ⟨Pi.single q (1 : ℂ)⟩ =
      if hlt : p.1 + q.1 + 1 < n - 1 then ⟨Pi.single ⟨p.1 + q.1 + 1, by omega⟩ (1 : ℂ)⟩
      else 0 := by
  ext k; change FiliformAssoc2.mulCoords (Pi.single p (1 : ℂ)) (Pi.single q (1 : ℂ)) k = _
  simp only [FiliformAssoc2.mulCoords]
  have hp_ne : p.1 ≠ (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp; omega
  have h2z : (if _ : k.1 + 2 = n then (Pi.single p (1 : ℂ) : Fin n → ℂ) ⟨n - 1, by omega⟩ *
      (Pi.single q (1 : ℂ) : Fin n → ℂ) ⟨n - 1, by omega⟩ else 0) = 0 := by
    split_ifs <;> simp [pi_single_apply_eq_zero (n := n) hp_ne (1 : ℂ)]
  rw [h2z, add_zero]
  by_cases hlt : p.1 + q.1 + 1 < n - 1
  · simp only [hlt, ↓reduceDIte]; split_ifs with hk
    · rw [shiftMul_single_single]
      by_cases hkeq : k = ⟨p.1 + q.1 + 1, by omega⟩
      · rw [hkeq]; simp
      · have hne : ¬ (p.1 + q.1 + 1 = k.1) := fun hv ↦ hkeq (Fin.ext hv.symm)
        simp [hne, Pi.single_eq_of_ne hkeq]
    · symm; exact pi_single_apply_eq_zero (n := n) (a := ⟨p.1 + q.1 + 1, by omega⟩) (b := k)
        (by dsimp; omega) (1 : ℂ)
  · simp only [hlt, ↓reduceDIte, FiliformAssoc2.zero_coords, Pi.zero_apply]; split_ifs with hk
    · rw [shiftMul_single_single]; simp [show ¬ (p.1 + q.1 + 1 = k.1) by omega]
    · rfl

private lemma filiformAssoc2_exists_ideal {n : ℕ} (hn : 3 ≤ n) :
    ∃ I : Submodule ℂ (FiliformAssoc2 ℂ n),
      IsIdeal (filiformBracket14 ℂ n) I ∧ IsAbelian (filiformBracket14 ℂ n) I ∧
      IsIdeal (filiformBracket15 ℂ n) I ∧ IsAbelian (filiformBracket15 ℂ n) I ∧
      Module.finrank ℂ I = (n + 1) / 2 := by
  have hB14 := isPoissonBracket_filiformBracket14 ℂ n
  have hB15 := isPoissonBracket_filiformBracket15 ℂ n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    let v : Fin m → FiliformAssoc2 ℂ (2 * m) := fun j ↦ ⟨Pi.single ⟨m - 1 + j.1, by omega⟩ 1⟩
    let I : Submodule ℂ (FiliformAssoc2 ℂ (2 * m)) := Submodule.span ℂ (Set.range v)
    have hv_mem : ∀ k : Fin (2 * m), m - 1 ≤ k.1 → k.1 < 2 * m - 1 →
        (⟨Pi.single k 1⟩ : FiliformAssoc2 ℂ (2 * m)) ∈ I := fun k hk1 hk2 ↦ by
      have hk : (⟨Pi.single k 1⟩ : FiliformAssoc2 ℂ (2 * m)) = v ⟨k.1 - (m - 1), by omega⟩ :=
        FiliformAssoc2.ext <| congrArg (fun i ↦ Pi.single i (1 : ℂ)) (Fin.ext (by dsimp; omega))
      exact hk ▸ Submodule.subset_span ⟨_, rfl⟩
    have hAssAb : IsAssocAbelian I := bilinear_zero_on_span (mulBil ℂ _) fun _ ha _ hb ↦ by
      rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩; rw [mulBil_apply]
      change (⟨Pi.single ⟨m - 1 + j₁.1, by omega⟩ (1 : ℂ)⟩ : FiliformAssoc2 ℂ (2 * m)) *
        ⟨Pi.single ⟨m - 1 + j₂.1, by omega⟩ (1 : ℂ)⟩ = 0
      rw [f2_eVec_mul_lt _ _ (by dsimp; omega) (by dsimp; omega)]
      simp [show ¬ ((⟨m - 1 + j₁.1, by omega⟩ : Fin (2 * m)).1 +
        (⟨m - 1 + j₂.1, by omega⟩ : Fin (2 * m)).1 + 1 < 2 * m - 1) by dsimp; omega]
    have hAssId : IsAssocIdeal I := by
      refine bilinear_mem_on_span_top (mulBil ℂ (FiliformAssoc2 ℂ (2 * m)))
        (FiliformAssoc2.span_basis_eq_top (R := ℂ) (n := 2 * m)) ?_
      rintro _ ⟨j, rfl⟩ _ ⟨r, rfl⟩; rw [mulBil_apply]
      by_cases hr : r.1 + 1 < 2 * m
      · have hmul := f2_eVec_mul_lt (n := 2 * m) ⟨m - 1 + j.1, by omega⟩ r (by dsimp; omega) hr
        rw [show (v j) * ⟨Pi.single r 1⟩ =
          if hlt : (⟨m - 1 + j.1, by omega⟩ : Fin (2 * m)).1 + r.1 + 1 < 2 * m - 1 then
            ⟨Pi.single ⟨(⟨m - 1 + j.1, by omega⟩ : Fin (2 * m)).1 + r.1 + 1, by omega⟩ (1 : ℂ)⟩
          else 0 from hmul]
        split_ifs with hlt
        · exact hv_mem _ (by dsimp; omega) hlt
        · exact I.zero_mem
      · have hlt := r.isLt; have hreq : r = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hz := f2_eVec_mul_top (n := 2 * m) (by omega) ⟨m - 1 + j.1, by omega⟩ (by dsimp; omega)
        rw [hreq, show (v j) * ⟨Pi.single ⟨2 * m - 1, by omega⟩ 1⟩ = 0 from hz]
        exact I.zero_mem
    have hB15_mem : ∀ x ∈ I, ∀ y : FiliformAssoc2 ℂ (2 * m), filiformBracket15 ℂ (2 * m) x y ∈ I :=
      fun x _ y ↦ by
        unfold filiformBracket15; simp only [hn, ↓reduceDIte]
        exact I.smul_mem _ (hv_mem ⟨2 * m - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    have hB15_zero : IsLieAbelian (filiformBracket15 ℂ (2 * m)) I :=
      bilinear_zero_on_span _ fun _ ha _ hb ↦ by
        rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩
        unfold filiformBracket15; simp only [hn, ↓reduceDIte]
        have h0_1 : (v j₁).coords ⟨0, by omega⟩ = 0 := pi_single_apply_eq_zero (by dsimp; omega) 1
        have h0_2 : (v j₂).coords ⟨0, by omega⟩ = 0 := pi_single_apply_eq_zero (by dsimp; omega) 1
        simp [rankOneBracket, h0_1, h0_2]
    have hdim : Module.finrank ℂ I = (2 * m + 1) / 2 := by
      have heq : Module.finrank ℂ I = m := finrank_span_single_idx_eq
        (FiliformAssoc2.toPiEquiv ℂ (2 * m)) (fun j : Fin m ↦ ⟨m - 1 + j.1, by omega⟩)
        (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      omega
    exact ⟨I, (isIdeal_iff_of_isPoissonBracket hB14).mpr fun x hx y ↦
        ⟨hAssId x hx y, by simp [filiformBracket14]⟩,
      isAbelian_iff.mpr fun x hx y hy ↦ ⟨hAssAb x hx y hy, by simp [filiformBracket14]⟩,
      (isIdeal_iff_of_isPoissonBracket hB15).mpr fun x hx y ↦ ⟨hAssId x hx y, hB15_mem x hx y⟩,
      isAbelian_iff.mpr fun x hx y hy ↦ ⟨hAssAb x hx y hy, hB15_zero x hx y hy⟩, hdim⟩
  · have hm : 1 ≤ m := by omega
    let eVec : Fin (2 * m + 1) → FiliformAssoc2 ℂ (2 * m + 1) := fun i ↦ ⟨Pi.single i 1⟩
    let v : Fin (m + 1) → FiliformAssoc2 ℂ (2 * m + 1) := fun j ↦
      if hj : j = 0 then eVec ⟨m - 1, by omega⟩ + Complex.I • eVec ⟨2 * m, by omega⟩
      else eVec ⟨m - 1 + j.1, by omega⟩
    let I : Submodule ℂ (FiliformAssoc2 ℂ (2 * m + 1)) := Submodule.span ℂ (Set.range v)
    have hv_mem : ∀ k : Fin (2 * m + 1), m ≤ k.1 → k.1 < 2 * m → eVec k ∈ I := fun k hk1 hk2 ↦ by
      have hk : eVec k = v ⟨k.1 - (m - 1), by omega⟩ := by
        have hne : (⟨k.1 - (m - 1), by omega⟩ : Fin (m + 1)) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [v, hne, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      exact hk ▸ Submodule.subset_span ⟨_, rfl⟩
    have hpair_zero : ∀ p q : Fin (2 * m + 1), p.1 < 2 * m → q.1 < 2 * m →
        2 * m ≤ p.1 + q.1 + 1 → eVec p * eVec q = 0 := fun p q hp hq hpq ↦ by
      have hmul := f2_eVec_mul_lt (n := 2 * m + 1) p q (by omega) (by omega)
      simp only [show ¬ (p.1 + q.1 + 1 < (2 * m + 1) - 1) from by omega, ↓reduceDIte] at hmul
      exact hmul
    have he_top_zero : ∀ p : Fin (2 * m + 1), p.1 < 2 * m →
        eVec p * eVec ⟨2 * m, by omega⟩ = 0 := fun p hp ↦ by
      simpa [eVec, show (2 * m + 1) - 1 = 2 * m from rfl] using
        f2_eVec_mul_top (n := 2 * m + 1) (by omega) p (by omega)
    have he_top_sq : eVec ⟨2 * m, by omega⟩ * eVec ⟨2 * m, by omega⟩ =
        eVec ⟨2 * m - 1, by omega⟩ := by
      simpa [eVec, show (2 * m + 1) - 1 = 2 * m from rfl,
        show (2 * m + 1) - 2 = 2 * m - 1 from by omega] using
        f2_eVec_top_sq (n := 2 * m + 1) (by omega)
    have hAssAb : IsAssocAbelian I := bilinear_zero_on_span (mulBil ℂ _) fun _ ha _ hb ↦ by
      rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩; rw [mulBil_apply]
      have hmul_smul : ∀ (c : ℂ) (a b : FiliformAssoc2 ℂ (2 * m + 1)),
          a * (c • b) = c • (a * b) := fun c a b ↦ by
        rw [mul_comm a, smul_mul_assoc, mul_comm b]
      by_cases hj1 : j₁ = 0 <;> by_cases hj2 : j₂ = 0
      · simp only [v, hj1, hj2, ↓reduceDIte]
        have hm_sq : eVec ⟨m - 1, by omega⟩ * eVec ⟨m - 1, by omega⟩ =
            eVec ⟨2 * m - 1, by omega⟩ := by
          have hmul := f2_eVec_mul_lt (n := 2 * m + 1) ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
          simp only [show (⟨m - 1, by omega⟩ : Fin (2 * m + 1)).1 +
            (⟨m - 1, by omega⟩ : Fin (2 * m + 1)).1 + 1 < (2 * m + 1) - 1 by dsimp; omega,
            ↓reduceDIte] at hmul
          exact hmul.trans <| congrArg
            (fun i ↦ ({ coords := Pi.single i (1 : ℂ) } : FiliformAssoc2 ℂ (2 * m + 1)))
            (Fin.ext (by dsimp; omega))
        have hm_top : eVec ⟨m - 1, by omega⟩ * eVec ⟨2 * m, by omega⟩ = 0 :=
          he_top_zero ⟨m - 1, by omega⟩ (by dsimp; omega)
        have htop_m : eVec ⟨2 * m, by omega⟩ * eVec ⟨m - 1, by omega⟩ = 0 := by
          rw [mul_comm (eVec ⟨2 * m, by omega⟩)]; exact hm_top
        simp [add_mul, mul_add, smul_mul_assoc, hmul_smul, hm_sq, hm_top, htop_m, he_top_sq,
          smul_smul, Complex.I_mul_I]
      · simp only [v, hj1, hj2, ↓reduceDIte, add_mul, smul_mul_assoc]
        have hj2v : 0 < j₂.1 := Nat.pos_of_ne_zero fun h ↦ hj2 (Fin.ext h)
        rw [hpair_zero _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
          mul_comm (eVec ⟨2 * m, _⟩), he_top_zero _ (by dsimp; omega), smul_zero, add_zero]
      · simp only [v, hj1, hj2, ↓reduceDIte, mul_add, hmul_smul]
        have hj1v : 0 < j₁.1 := Nat.pos_of_ne_zero fun h ↦ hj1 (Fin.ext h)
        rw [hpair_zero _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
          he_top_zero _ (by dsimp; omega), smul_zero, add_zero]
      · simp only [v, hj1, hj2, ↓reduceDIte]
        have hj1v : 0 < j₁.1 := Nat.pos_of_ne_zero fun h ↦ hj1 (Fin.ext h)
        have hj2v : 0 < j₂.1 := Nat.pos_of_ne_zero fun h ↦ hj2 (Fin.ext h)
        exact hpair_zero _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hAssId : IsAssocIdeal I := by
      refine bilinear_mem_on_span_top (mulBil ℂ (FiliformAssoc2 ℂ (2 * m + 1)))
        (FiliformAssoc2.span_basis_eq_top (R := ℂ) (n := 2 * m + 1)) ?_
      rintro _ ⟨j, rfl⟩ _ ⟨r, rfl⟩; rw [mulBil_apply]
      have he_mem : ∀ p : Fin (2 * m + 1), m - 1 ≤ p.1 → p.1 < 2 * m →
          eVec p * eVec r ∈ I := fun p hp1 hp2 ↦ by
        by_cases hr : r.1 < 2 * m
        · have hmul := f2_eVec_mul_lt (n := 2 * m + 1) p r (by omega) (by omega)
          rw [show eVec p * eVec r =
            if hlt : p.1 + r.1 + 1 < (2 * m + 1) - 1 then
              eVec ⟨p.1 + r.1 + 1, by omega⟩
            else 0 from hmul]
          split_ifs with hlt
          · exact hv_mem _ (by dsimp; omega) (by dsimp at *; omega)
          · exact I.zero_mem
        · have hlt := r.isLt; have hreq : r = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hreq, he_top_zero p hp2]; exact I.zero_mem
      by_cases hj : j = 0
      · simp only [v, hj, ↓reduceDIte, add_mul, smul_mul_assoc]
        refine I.add_mem (he_mem _ (by dsimp; omega) (by dsimp; omega)) (I.smul_mem _ ?_)
        change eVec ⟨2 * m, by omega⟩ * eVec r ∈ I
        by_cases hr : r.1 < 2 * m
        · rw [mul_comm (eVec ⟨2 * m, by omega⟩), he_top_zero r hr]; exact I.zero_mem
        · have hlt := r.isLt; have hreq : r = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hreq, he_top_sq]; exact hv_mem _ (by dsimp; omega) (by dsimp; omega)
      · simp only [v, hj, ↓reduceDIte]; exact he_mem _ (by dsimp; omega) (by dsimp; omega)
    have hB15_mem : ∀ x ∈ I, ∀ y : FiliformAssoc2 ℂ (2 * m + 1),
        filiformBracket15 ℂ (2 * m + 1) x y ∈ I := fun x _ y ↦ by
      unfold filiformBracket15; simp only [hn, ↓reduceDIte]
      exact I.smul_mem _ (hv_mem ⟨2 * m + 1 - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    have hbr_zero : ∀ j a : Fin (m + 1), j ≠ 0 →
        filiformBracket15 ℂ (2 * m + 1) (v j) (v a) = 0 := fun j a hj ↦ by
      have hjv : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      have h0 : (v j).coords 0 = 0 := by
        simp only [v, hj, ↓reduceDIte, eVec]; exact pi_single_apply_eq_zero (by dsimp; omega) 1
      have htop : (v j).coords ⟨2 * m, by omega⟩ = 0 := by
        simp only [v, hj, ↓reduceDIte, eVec]; exact pi_single_apply_eq_zero (by dsimp; omega) 1
      unfold filiformBracket15; simp only [hn, ↓reduceDIte]
      simp only [rankOneBracket, LinearMap.coe_mk, AddHom.coe_mk, FiliformAssoc2.toPiEquiv_apply]
      have h0z : (⟨0, by omega⟩ : Fin (2 * m + 1)) = 0 := rfl
      have htz : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := rfl
      rw [h0z, htz, h0, htop]; simp
    have hB15_zero : IsLieAbelian (filiformBracket15 ℂ (2 * m + 1)) I :=
      bilinear_zero_on_span _ fun _ ha _ hb ↦ by
        rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩
        by_cases hj1 : j₁ = 0
        · by_cases hj2 : j₂ = 0
          · subst hj1 hj2; exact hB15.apply_self _
          · rw [hB15.skew (v j₁) (v j₂), hbr_zero j₂ j₁ hj2, neg_zero]
        · exact hbr_zero j₁ j₂ hj1
    have hdim : Module.finrank ℂ I = (2 * m + 1 + 1) / 2 := by
      rw [finrank_span_of_coord (fun j : Fin (m + 1) ↦
        (LinearMap.proj ⟨m - 1 + j.1, by omega⟩).comp
          (FiliformAssoc2.toPiEquiv ℂ (2 * m + 1)).toLinearMap)]
      · simp only [Fintype.card_fin]; omega
      · intro j; change (v j).coords ⟨m - 1 + j.1, by omega⟩ = 1
        by_cases hj : j = 0
        · subst hj
          have h0eq : (⟨m - 1 + (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * m + 1)) =
              ⟨m - 1, by omega⟩ := Fin.ext rfl
          simp only [v, ↓reduceDIte, eVec, FiliformAssoc2.add_coords, FiliformAssoc2.smul_coords,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [h0eq, Pi.single_eq_same, pi_single_apply_eq_zero (by dsimp; omega) 1,
            mul_zero, add_zero]
        · simp [v, hj, eVec]
      · intro j₁ j₂ hne; change (v j₂).coords ⟨m - 1 + j₁.1, by omega⟩ = 0
        by_cases hj2 : j₂ = 0
        · subst hj2
          simp only [v, ↓reduceDIte, eVec, FiliformAssoc2.add_coords, FiliformAssoc2.smul_coords,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hne' : (m - 1 : ℕ) ≠ m - 1 + j₁.1 := fun h ↦ hne (Fin.ext (by dsimp at *; omega))
          rw [pi_single_apply_eq_zero (a := ⟨m - 1, by omega⟩) hne' 1,
            pi_single_apply_eq_zero (by dsimp; omega) 1, mul_zero, add_zero]
        · simp only [v, hj2, ↓reduceDIte, eVec]
          exact pi_single_apply_eq_zero
            (by intro h; apply hne; exact Fin.ext (by dsimp at *; omega)) 1
    exact ⟨I, (isIdeal_iff_of_isPoissonBracket hB14).mpr fun x hx y ↦
        ⟨hAssId x hx y, by simp [filiformBracket14]⟩,
      isAbelian_iff.mpr fun x hx y hy ↦ ⟨hAssAb x hx y hy, by simp [filiformBracket14]⟩,
      (isIdeal_iff_of_isPoissonBracket hB15).mpr fun x hx y ↦ ⟨hAssId x hx y, hB15_mem x hx y⟩,
      isAbelian_iff.mpr fun x hx y hy ↦ ⟨hAssAb x hx y hy, hB15_zero x hx y hy⟩, hdim⟩

/-- For $\mathcal{P}_{1,4}^n$ ($n \geq 3$) over $\mathbb{C}$, both $\alpha$ and $\beta$ equal
$\lceil n / 2 \rceil = (n + 1) / 2$. -/
theorem filiform14_alpha_eq_beta {n : ℕ} (hn : 3 ≤ n) :
    alpha ℂ (filiformBracket14 ℂ n) = (n + 1) / 2 ∧
      beta ℂ (filiformBracket14 ℂ n) = (n + 1) / 2 := by
  have hup := (alpha_le_alphaA ℂ (filiformBracket14 ℂ n)).trans (filiformAssoc2_alphaA_le hn)
  obtain ⟨I, hId, hAb, _, _, hdim⟩ := filiformAssoc2_exists_ideal hn
  exact alpha_eq_beta_of_bounds hup (hdim ▸ finrank_le_beta ℂ hId hAb)

/-- For $\mathcal{P}_{1,5}^n$ ($n \geq 3$) over $\mathbb{C}$, both $\alpha$ and $\beta$ equal
$\lceil n / 2 \rceil = (n + 1) / 2$. -/
theorem filiform15_alpha_eq_beta {n : ℕ} (hn : 3 ≤ n) :
    alpha ℂ (filiformBracket15 ℂ n) = (n + 1) / 2 ∧
      beta ℂ (filiformBracket15 ℂ n) = (n + 1) / 2 := by
  have hup := (alpha_le_alphaA ℂ (filiformBracket15 ℂ n)).trans (filiformAssoc2_alphaA_le hn)
  obtain ⟨I, _, _, hId, hAb, hdim⟩ := filiformAssoc2_exists_ideal hn
  exact alpha_eq_beta_of_bounds hup (hdim ▸ finrank_le_beta ℂ hId hAb)

end FiliformAssoc2Invariants

end PoissonAlgebra

end Papers.arxiv_2405_05859
