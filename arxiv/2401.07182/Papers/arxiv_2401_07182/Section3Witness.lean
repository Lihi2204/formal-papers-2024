module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, "Erroneous proofs of the
   wildness of some automorphisms of free metabelian Lie algebras", arXiv:2401.07182 (v1),
   https://arxiv.org/abs/2401.07182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import PaperLib.Algebra.Lie.FreeMetabelian.Jacobian
public import PaperLib.Algebra.Lie.FreeMetabelian.Shmelkin
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame

/-!
# Section 3 (Part I): Target Automorphism `ψ` and Explicit Tame Approximations

This module formalizes the target automorphism `ψ` and explicit tame approximations from Section 3
("On the paper by Özkurt and Ekici", `main.tex` lines 424–460) of
Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian Lie
algebras* (`arXiv:2401.07182v1`):

* **Target automorphism `ψ` (`main.tex:429-432, 455`)**: `ozkurtEkiciPsi K n hn` (`4 ≤ n`), sending
  `x₀ ↦ x₀ + ⁅⁅x₀, ⁅x₁, x₂⁆⁆, x₃⁆` and fixing `xᵢ` (`i ≠ 0`), with `ψ ∈ IAut K _ 3`.
* **Explicit tame approximations (`main.tex:455-460`)**:
  `exists_tame_approx_ozkurtEkiciPsi_of_five_le` (`5 ≤ n`, arbitrary `CommRing K`) and
  `exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three` (`n = 4`, `IsUnit (3 : K)`).

## Main declarations

* `Papers.arxiv_2401_07182.coeff_jacobian_eq_of_inv_mul_mem_IAut`,
  `Papers.arxiv_2401_07182.coeff_jacobian_sub_one_eq_zero_of_mem_IAut`
* `Papers.arxiv_2401_07182.ozkurtEkiciPsi`, `Papers.arxiv_2401_07182.ozkurtEkiciPsi_apply_zero`,
  `Papers.arxiv_2401_07182.ozkurtEkiciPsi_apply_ne_zero`,
  `Papers.arxiv_2401_07182.ozkurtEkiciPsi_mem_IAut_three`,
  `Papers.arxiv_2401_07182.jacobian_ozkurtEkiciPsi_sub_one`
* `Papers.arxiv_2401_07182.ShearGenerator`, `Papers.arxiv_2401_07182.elemShear`,
  `Papers.arxiv_2401_07182.commShear`, `Papers.arxiv_2401_07182.commShear3`
* `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi_of_five_le`,
  `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three`

## Source correspondence

* `main.tex` (`arXiv:2401.07182v1`), lines 424–460.

## Formalization Notes

* Line 455 cites `[BD93-2]` without characteristic restriction; tame degree-`4` approximations exist
  when `5 ≤ n` (over any `CommRing K`) or `n = 4` with `IsUnit (3 : K)`, whereas `Section3` proves
  that none exists for `(n = 4, CharP K 3)`.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2401_07182

open LieAlgebra

/-! ### 1. Polynomial degree filtration and Jacobian criterion for `IAut` -/

section DegreeFiltration

open FreeMetabelianLie

private def monDeg {X : Type*} (α : X →₀ ℕ) : ℕ := α.sum fun _ e ↦ e
private lemma monDeg_zero {X : Type*} : monDeg (0 : X →₀ ℕ) = 0 := by simp [monDeg]
private lemma monDeg_single {X : Type*} (x : X) (n : ℕ) : monDeg (Finsupp.single x n) = n := by
  simp [monDeg]
private lemma monDeg_add {X : Type*} (α β : X →₀ ℕ) : monDeg (α + β) = monDeg α + monDeg β :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private def polyHomog {R X : Type*} [CommRing R] (d : ℕ) (p : MvPolynomial X R) : Prop :=
  ∀ α : X →₀ ℕ, monDeg α ≠ d → p.coeff α = 0
private def polyTail {R X : Type*} [CommRing R] (k : ℕ) (p : MvPolynomial X R) : Prop :=
  ∀ α : X →₀ ℕ, monDeg α < k → p.coeff α = 0

private lemma polyHomog_zero {R X : Type*} [CommRing R] (d : ℕ) :
    polyHomog d (0 : MvPolynomial X R) := fun _ _ ↦ by simp
private lemma polyHomog_add {R X : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial X R}
    (hp : polyHomog d p) (hq : polyHomog d q) : polyHomog d (p + q) := fun α hα ↦ by
  simp [hp α hα, hq α hα]
private lemma polyHomog_sub {R X : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial X R}
    (hp : polyHomog d p) (hq : polyHomog d q) : polyHomog d (p - q) := fun α hα ↦ by
  simp [hp α hα, hq α hα]
private lemma polyHomog_smul {R X : Type*} [CommRing R] {d : ℕ} (r : R) {p : MvPolynomial X R}
    (hp : polyHomog d p) : polyHomog d (r • p) := fun α hα ↦ by simp [hp α hα]

private lemma polyHomog_one {R X : Type*} [CommRing R] : polyHomog 0 (1 : MvPolynomial X R) :=
  fun α hα ↦ by
    classical
    rw [MvPolynomial.coeff_one]; split_ifs with h
    · exact absurd (h ▸ monDeg_zero) hα
    · rfl

private lemma polyHomog_X {R X : Type*} [CommRing R] (x : X) :
    polyHomog 1 (MvPolynomial.X x : MvPolynomial X R) := fun α hα ↦ by
  classical
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs with h
  · exact absurd (h ▸ monDeg_single x 1) hα
  · rfl

private lemma polyHomog_mul {R X : Type*} [CommRing R] {d₁ d₂ : ℕ} {p q : MvPolynomial X R}
    (hp : polyHomog d₁ p) (hq : polyHomog d₂ q) : polyHomog (d₁ + d₂) (p * q) := fun α hα ↦ by
  classical
  rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have hsum : monDeg uv.1 + monDeg uv.2 = monDeg α := by
    rw [← monDeg_add, Finset.mem_antidiagonal.1 huv]
  by_cases h1 : monDeg uv.1 = d₁
  · rw [hq uv.2 (by omega), mul_zero]
  · rw [hp uv.1 h1, zero_mul]

private lemma polyTail_zero {R X : Type*} [CommRing R] (k : ℕ) :
    polyTail k (0 : MvPolynomial X R) := fun _ _ ↦ by simp
private lemma polyTail_add {R X : Type*} [CommRing R] {k : ℕ} {p q : MvPolynomial X R}
    (hp : polyTail k p) (hq : polyTail k q) : polyTail k (p + q) := fun α hα ↦ by
  simp [hp α hα, hq α hα]
private lemma polyTail_sub {R X : Type*} [CommRing R] {k : ℕ} {p q : MvPolynomial X R}
    (hp : polyTail k p) (hq : polyTail k q) : polyTail k (p - q) := fun α hα ↦ by
  simp [hp α hα, hq α hα]
private lemma polyTail_neg {R X : Type*} [CommRing R] {k : ℕ} {p : MvPolynomial X R}
    (hp : polyTail k p) : polyTail k (-p) := fun α hα ↦ by simp [hp α hα]
private lemma polyTail_smul {R X : Type*} [CommRing R] {k : ℕ} (r : R) {p : MvPolynomial X R}
    (hp : polyTail k p) : polyTail k (r • p) := fun α hα ↦ by simp [hp α hα]
private lemma polyTail_mono {R X : Type*} [CommRing R] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {p : MvPolynomial X R} (hp : polyTail k₂ p) : polyTail k₁ p :=
  fun α hα ↦ hp α (lt_of_lt_of_le hα hle)
private lemma polyTail_of_polyHomog {R X : Type*} [CommRing R] {k d : ℕ} (hkd : k ≤ d)
    {p : MvPolynomial X R} (hp : polyHomog d p) : polyTail k p := fun α hα ↦ hp α (by omega)

private lemma polyTail_mul {R X : Type*} [CommRing R] {k₁ k₂ : ℕ} {p q : MvPolynomial X R}
    (hp : polyTail k₁ p) (hq : polyTail k₂ q) : polyTail (k₁ + k₂) (p * q) := fun α hα ↦ by
  classical
  rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have hsum : monDeg uv.1 + monDeg uv.2 = monDeg α := by
    rw [← monDeg_add, Finset.mem_antidiagonal.1 huv]
  by_cases h1 : monDeg uv.1 < k₁
  · rw [hp uv.1 h1, zero_mul]
  · rw [hq uv.2 (by omega), mul_zero]

private lemma polyTail_sum {R X ι : Type*} [CommRing R] {k : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial X R) (hf : ∀ i ∈ s, polyTail k (f i)) :
    polyTail k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyTail_zero k
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact polyTail_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma freeMagma_length_pos {X : Type*} (w : FreeMagma X) : 1 ≤ w.length := by
  induction w with
  | ih1 _ => rfl
  | ih2 u v hu hv => change 1 ≤ u.length + v.length; omega

private lemma word_yPart_polyHomog_or_zero {R X : Type*} [CommRing R] (w : FreeMagma X) :
    (w.length = 1 ∧ polyHomog 1 (finsuppToMvPolynomial R X
      (shmelkinHom R X (mk R X (TauCeti.FreeLieAlgebra.word R w))).yPart)) ∨
    (shmelkinHom R X (mk R X (TauCeti.FreeLieAlgebra.word R w))).yPart = 0 := by
  induction w with
  | ih1 x =>
    refine Or.inl ⟨rfl, ?_⟩
    simp only [TauCeti.FreeLieAlgebra.word_of, mk_of, shmelkinHom_of,
      finsuppToMvPolynomial_single, one_smul]
    exact polyHomog_X x
  | ih2 u v _ _ => right; rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, LieHom.map_lie]; rfl

private lemma foxDeriv_word_polyHomog {R X : Type*} [CommRing R] (w : FreeMagma X) (j : X) :
    polyHomog (w.length - 1) (foxDeriv j (mk R X (TauCeti.FreeLieAlgebra.word R w))) := by
  classical
  induction w with
  | ih1 x =>
    simp only [TauCeti.FreeLieAlgebra.word_of, FreeMagma.length, Nat.sub_self, mk_of, foxDeriv_of]
    split_ifs; · exact polyHomog_one
    · exact polyHomog_zero 0
  | ih2 u v hu hv =>
    have hul := freeMagma_length_pos u; have hvl := freeMagma_length_pos v
    rw [show (u * v).length - 1 = u.length + v.length - 1 from rfl,
      TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, foxDeriv_lie]
    refine polyHomog_sub ?_ ?_
    · rcases word_yPart_polyHomog_or_zero (R := R) u with ⟨_, hpy⟩ | hy0
      · rw [show u.length + v.length - 1 = 1 + (v.length - 1) by omega]; exact polyHomog_mul hpy hv
      · rw [hy0, map_zero, zero_mul]; exact polyHomog_zero _
    · rcases word_yPart_polyHomog_or_zero (R := R) v with ⟨_, hpy⟩ | hy0
      · rw [show u.length + v.length - 1 = 1 + (u.length - 1) by omega]; exact polyHomog_mul hpy hu
      · rw [hy0, map_zero, zero_mul]; exact polyHomog_zero _

private lemma foxDeriv_mem_homogeneousSubmodule_polyHomog {R X : Type*} [CommRing R] {d : ℕ}
    {u : FreeMetabelianLie R X} (hu : u ∈ homogeneousSubmodule R X d) (j : X) :
    polyHomog (d - 1) (foxDeriv j u) := by
  rw [homogeneousSubmodule_def] at hu; obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hu; clear hu
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h; rw [← (hw : w.length = d)]; exact foxDeriv_word_polyHomog w j
  | zero => simp only [map_zero, foxDeriv_zero]; exact polyHomog_zero _
  | add _ _ _ _ ha hb => simp only [map_add, foxDeriv_add]; exact polyHomog_add ha hb
  | smul r _ _ ha => simp only [map_smul, foxDeriv_smul]; exact polyHomog_smul r ha

private lemma mem_tailSubmodule_iff_yPart_and_foxDeriv_polyTail {R X : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {u : FreeMetabelianLie R X} :
    u ∈ tailSubmodule R X k ↔
      (shmelkinHom R X u).yPart = 0 ∧ ∀ j : X, polyTail k (foxDeriv j u) := by
  classical
  constructor
  · intro hu
    have hu1 : u ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
      rw [← tailSubmodule_one]; exact tailSubmodule_antitone R X hk hu
    refine ⟨(mem_derivedSeries_one_iff_yPart_eq_zero u).1 hu1, fun j ↦ ?_⟩
    let S : Submodule R (FreeMetabelianLie R X) :=
      { carrier := {x | polyTail k (foxDeriv j x)}
        zero_mem' := by simp only [Set.mem_ofPred_eq, foxDeriv_zero]; exact polyTail_zero k
        add_mem' := fun {a b} ha hb ↦ by
          change polyTail k (foxDeriv j (a + b)); rw [foxDeriv_add]; exact polyTail_add ha hb
        smul_mem' := fun r {a} ha ↦ by
          change polyTail k (foxDeriv j (r • a)); rw [foxDeriv_smul]; exact polyTail_smul r ha }
    have hle : (tailSubmodule R X k).toSubmodule ≤ S := by
      rw [tailSubmodule_toSubmodule]; exact iSup_le fun d ↦ iSup_le fun _ _ hx ↦
        polyTail_of_polyHomog (by omega) (foxDeriv_mem_homogeneousSubmodule_polyHomog hx j)
    exact hle hu
  · rintro ⟨hy, htail⟩
    have hu1 : u ∈ tailSubmodule R X 1 := by
      rw [tailSubmodule_one, mem_derivedSeries_one_iff_yPart_eq_zero]; exact hy
    rw [mem_tailSubmodule_iff]; intro d hdk; by_cases hd1 : d ≤ 1
    · exact (mem_tailSubmodule_iff R X).1 hu1 d hd1
    · set ud := (DirectSum.decompose (homogeneousSubmodule R X) u d : FreeMetabelianLie R X)
      have hud_mem : ud ∈ homogeneousSubmodule R X d :=
        (DirectSum.decompose (homogeneousSubmodule R X) u d).2
      have hud_der : ud ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
        rw [← tailSubmodule_one]
        exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (by omega) hud_mem)
      rw [← foxDeriv_eq_zero_iff_of_mem_derivedSeries_one hud_der]; intro j; ext α
      rw [show (0 : MvPolynomial X R).coeff α = 0 by simp]
      by_cases hdeg : monDeg α = d - 1
      · have hsum_u := (DirectSum.sum_support_decompose (homogeneousSubmodule R X) u).symm
        let foxCoeff : FreeMetabelianLie R X →+ R :=
          { toFun := fun x ↦ (foxDeriv j x).coeff α, map_zero' := by simp,
            map_add' := fun a b ↦ by simp [foxDeriv_add] }
        have happ := congrArg foxCoeff hsum_u
        rw [map_sum, show foxCoeff u = 0 from htail j α (by omega)] at happ
        by_cases hdsupp : d ∈ (DirectSum.decompose (homogeneousSubmodule R X) u).support
        · rw [Finset.sum_eq_single d] at happ
          · exact happ.symm
          · intro c _ hcd; by_cases hc1 : c ≤ 1
            · rw [show foxCoeff _ = (foxDeriv j _).coeff α from rfl,
                (mem_tailSubmodule_iff R X).1 hu1 c hc1, foxDeriv_zero]; simp
            · exact foxDeriv_mem_homogeneousSubmodule_polyHomog
                (DirectSum.decompose (homogeneousSubmodule R X) u c).2 j α (by omega)
          · intro hd_not; exact absurd hdsupp hd_not
        · have hud0 := DFinsupp.notMem_support_iff.1 hdsupp
          rw [show ud = 0 by simp [ud, hud0], foxDeriv_zero]; simp
      · exact foxDeriv_mem_homogeneousSubmodule_polyHomog hud_mem j α hdeg

private lemma mem_IAut_iff_jacobian_sub_one_polyTail {R X : Type*} [CommRing R] [DecidableEq X]
    {k : ℕ} (hk : 1 ≤ k) {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ1 : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k ↔
      ∀ i j : X, polyTail k ((jacobian φ.toLieHom - 1) i j) := by
  rw [mem_IAut_iff_of]; refine ⟨fun h i j ↦ ?_, fun h i ↦ ?_⟩
  · rw [show (jacobian φ.toLieHom - 1) i j = foxDeriv j (φ (of R i) - of R i) by
      simp [Matrix.sub_apply, Matrix.one_apply, foxDeriv_sub, foxDeriv_of]]
    exact ((mem_tailSubmodule_iff_yPart_and_foxDeriv_polyTail hk).1 (h i)).2 j
  · refine (mem_tailSubmodule_iff_yPart_and_foxDeriv_polyTail hk).2 ⟨?_, fun j ↦ ?_⟩
    · have hi1 : φ (of R i) - of R i ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
        rw [← tailSubmodule_one]; exact mem_IAut_iff_of.1 hφ1 i
      exact (mem_derivedSeries_one_iff_yPart_eq_zero _).1 hi1
    · rw [show foxDeriv j (φ (of R i) - of R i) = (jacobian φ.toLieHom - 1) i j by
        simp [Matrix.sub_apply, Matrix.one_apply, foxDeriv_sub, foxDeriv_of]]
      exact h i j

private lemma inv_mul_mem_IAut_iff_jacobian_sub_polyTail {R X : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {φ ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ1 : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1)
    (hψ1 : ψ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    φ⁻¹ * ψ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k ↔
      ∀ i j : X, polyTail k ((jacobian φ.toLieHom - jacobian ψ.toLieHom) i j) := by
  have hmap_le : ∀ (ρ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X)
      {x : FreeMetabelianLie R X}, x ∈ tailSubmodule R X k → ρ x ∈ tailSubmodule R X k := by
    intro ρ x hx; rw [tailSubmodule_eq_lowerCentralSeries] at hx ⊢
    exact LieIdeal.map_lowerCentralSeries_le (f := ρ.toLieHom) k (LieIdeal.mem_map hx)
  have hiff_gen : φ⁻¹ * ψ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k ↔
      ∀ i : X, φ (of R i) - ψ (of R i) ∈ tailSubmodule R X k := by
    rw [mem_IAut_iff_of]; refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := (tailSubmodule R X k).neg_mem (hmap_le φ (h i))
      rwa [LieEquiv.aut_mul_apply, map_sub,
        show φ (φ⁻¹ (ψ (of R i))) = ψ (of R i) from φ.apply_symm_apply _, neg_sub] at hi
    · have hi := hmap_le φ⁻¹ ((tailSubmodule R X k).neg_mem (h i))
      rwa [neg_sub, map_sub, ← LieEquiv.aut_mul_apply,
        show φ⁻¹ (φ (of R i)) = of R i from φ.symm_apply_apply _] at hi
  rw [hiff_gen]; refine ⟨fun h i j ↦ ?_, fun h i ↦ ?_⟩
  · rw [show (jacobian φ.toLieHom - jacobian ψ.toLieHom) i j =
      foxDeriv j (φ (of R i) - ψ (of R i)) by simp [Matrix.sub_apply, foxDeriv_sub]]
    exact ((mem_tailSubmodule_iff_yPart_and_foxDeriv_polyTail hk).1 (h i)).2 j
  · refine (mem_tailSubmodule_iff_yPart_and_foxDeriv_polyTail hk).2 ⟨?_, fun j ↦ ?_⟩
    · have hmem1 : φ (of R i) - ψ (of R i) ∈
          LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
        rw [show φ (of R i) - ψ (of R i) = (φ (of R i) - of R i) - (ψ (of R i) - of R i) by abel,
          ← tailSubmodule_one]
        exact (tailSubmodule R X 1).sub_mem (mem_IAut_iff_of.1 hφ1 i) (mem_IAut_iff_of.1 hψ1 i)
      exact (mem_derivedSeries_one_iff_yPart_eq_zero _).1 hmem1
    · rw [show foxDeriv j (φ (of R i) - ψ (of R i)) =
        (jacobian φ.toLieHom - jacobian ψ.toLieHom) i j by simp [Matrix.sub_apply, foxDeriv_sub]]
      exact h i j

/-- If `φ, ψ ∈ IAut 1` satisfy `φ⁻¹ * ψ ∈ IAut k` (`1 ≤ k`), then their metabelian Fox Jacobians
have identical coefficients on every monomial of total degree strictly less than `k`. -/
theorem coeff_jacobian_eq_of_inv_mul_mem_IAut {R X : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {φ ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ1 : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1)
    (hψ1 : ψ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1)
    (happrox : φ⁻¹ * ψ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k)
    (i j : X) (α : X →₀ ℕ) (hα : (α.sum fun _ e ↦ e) < k) :
    (jacobian φ.toLieHom i j).coeff α = (jacobian ψ.toLieHom i j).coeff α := by
  have h := (inv_mul_mem_IAut_iff_jacobian_sub_polyTail hk hφ1 hψ1).1 happrox i j α hα
  rw [Matrix.sub_apply] at h; exact sub_eq_zero.1 (by simpa using h)

/-- If `φ ∈ IAut k` (`1 ≤ k`), every entry of `jacobian φ - 1` has zero coefficients on all
monomials of total degree strictly less than `k`. -/
theorem coeff_jacobian_sub_one_eq_zero_of_mem_IAut {R X : Type*} [CommRing R] [DecidableEq X]
    {k : ℕ} (hk : 1 ≤ k) {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k)
    (i j : X) (α : X →₀ ℕ) (hα : (α.sum fun _ e ↦ e) < k) :
    ((jacobian φ.toLieHom - 1) i j).coeff α = 0 :=
  (mem_IAut_iff_jacobian_sub_one_polyTail hk (LieEquiv.IAut_antitone hk hφ)).1 hφ i j α hα

end DegreeFiltration

/-! ### 2. The Özkurt–Ekici automorphism `ψ` (`main.tex:429-432, 455`) -/

section TargetAutomorphism

open FreeMetabelianLie

private noncomputable def ozkurtEkiciTerm (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    FreeMetabelianLie K (Fin n) :=
  ⁅⁅of K (⟨0, by omega⟩ : Fin n),
    ⁅of K (⟨1, by omega⟩ : Fin n), of K (⟨2, by omega⟩ : Fin n)⁆⁆,
    of K (⟨3, by omega⟩ : Fin n)⁆

private lemma lie_mem_derivedSeries_one {R X : Type*} [CommRing R] (a b : FreeMetabelianLie R X) :
    ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

private lemma of_mem_homogeneous_one {R X : Type*} [CommRing R] (x : X) :
    of R x ∈ homogeneousSubmodule R X 1 := by
  rw [homogeneousSubmodule_one]; exact Submodule.subset_span ⟨x, rfl⟩

private lemma ozkurtEkiciTerm_mem_homogeneous_four (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    ozkurtEkiciTerm K n hn ∈ homogeneousSubmodule K (Fin n) 4 :=
  SetLike.GradedBracket.bracket_mem
    (SetLike.GradedBracket.bracket_mem (of_mem_homogeneous_one _)
      (SetLike.GradedBracket.bracket_mem (of_mem_homogeneous_one _) (of_mem_homogeneous_one _)))
    (of_mem_homogeneous_one _)

private noncomputable def ozkurtEkiciShiftHom (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (c : K) : FreeMetabelianLie K (Fin n) →ₗ⁅K⁆ FreeMetabelianLie K (Fin n) :=
  lift K fun i ↦ if i = ⟨0, by omega⟩ then of K ⟨0, by omega⟩ + c • ozkurtEkiciTerm K n hn
    else of K i

private lemma ozkurtEkiciShiftHom_term (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) (c : K) :
    ozkurtEkiciShiftHom K n hn c (ozkurtEkiciTerm K n hn) = ozkurtEkiciTerm K n hn := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h30 : (⟨3, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have hw : c • ozkurtEkiciTerm K n hn ∈
      LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1 :=
    Submodule.smul_mem _ c (lie_mem_derivedSeries_one _ _)
  have h12 := lie_mem_derivedSeries_one (of K (⟨1, by omega⟩ : Fin n)) (of K ⟨2, by omega⟩)
  have hcomm : ⁅c • ozkurtEkiciTerm K n hn,
      ⁅of K (⟨1, by omega⟩ : Fin n), of K (⟨2, by omega⟩ : Fin n)⁆⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero _ _
      (⟨_, hw⟩ : LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) ⟨_, h12⟩)
  unfold ozkurtEkiciTerm ozkurtEkiciShiftHom
  simp only [LieHom.map_lie, lift_of_apply, ↓reduceIte, h10, h20, h30, add_lie, hcomm, add_zero]

/-- The Özkurt–Ekici automorphism `ψ = (x₁ + [[x₁, [x₂, x₃]], x₄], x₂, …, xₙ)` of
`FreeMetabelianLie K (Fin n)` (`n ≥ 4`), indexed on `Fin n` with `0, 1, 2, 3` representing
`x₁, x₂, x₃, x₄`. -/
noncomputable def ozkurtEkiciPsi (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n) where
  toFun := ozkurtEkiciShiftHom K n hn 1
  invFun := ozkurtEkiciShiftHom K n hn (-1)
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' := fun {x y} ↦ LieHom.map_lie _ x y
  left_inv x := by
    have hcomp : (ozkurtEkiciShiftHom K n hn (-1)).comp (ozkurtEkiciShiftHom K n hn 1) =
        LieHom.id := hom_ext fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp only [LieHom.comp_apply, LieHom.id_apply]
        rw [show ozkurtEkiciShiftHom K n hn 1 (of K (⟨0, by omega⟩ : Fin n)) =
          of K ⟨0, by omega⟩ + (1 : K) • ozkurtEkiciTerm K n hn by simp [ozkurtEkiciShiftHom],
          map_add, map_smul, ozkurtEkiciShiftHom_term]
        simp only [ozkurtEkiciShiftHom, lift_of_apply, ↓reduceIte]; module
      · simp [ozkurtEkiciShiftHom, hi]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : (ozkurtEkiciShiftHom K n hn 1).comp (ozkurtEkiciShiftHom K n hn (-1)) =
        LieHom.id := hom_ext fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp only [LieHom.comp_apply, LieHom.id_apply]
        rw [show ozkurtEkiciShiftHom K n hn (-1) (of K (⟨0, by omega⟩ : Fin n)) =
          of K ⟨0, by omega⟩ + (-1 : K) • ozkurtEkiciTerm K n hn by simp [ozkurtEkiciShiftHom],
          map_add, map_smul, ozkurtEkiciShiftHom_term]
        simp only [ozkurtEkiciShiftHom, lift_of_apply, ↓reduceIte]; module
      · simp [ozkurtEkiciShiftHom, hi]
    exact DFunLike.congr_fun hcomp x

/-- Action of `ozkurtEkiciPsi K n hn` on the first generator `x₀`. -/
@[simp] theorem ozkurtEkiciPsi_apply_zero (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    ozkurtEkiciPsi K n hn (of K ⟨0, by omega⟩) =
      of K ⟨0, by omega⟩ +
        ⁅⁅of K (⟨0, by omega⟩ : Fin n),
          ⁅of K (⟨1, by omega⟩ : Fin n), of K (⟨2, by omega⟩ : Fin n)⁆⁆,
          of K (⟨3, by omega⟩ : Fin n)⁆ := by
  change ozkurtEkiciShiftHom K n hn 1 (of K ⟨0, by omega⟩) = _
  simp [ozkurtEkiciShiftHom, ozkurtEkiciTerm]

/-- `ozkurtEkiciPsi K n hn` fixes every generator `xᵢ` with `i ≠ 0`. -/
theorem ozkurtEkiciPsi_apply_ne_zero (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    ozkurtEkiciPsi K n hn (of K i) = of K i := by
  change ozkurtEkiciShiftHom K n hn 1 (of K i) = of K i; simp [ozkurtEkiciShiftHom, hi]

/-- `ozkurtEkiciPsi K n hn` belongs to `LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 3`. -/
theorem ozkurtEkiciPsi_mem_IAut_three (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    ozkurtEkiciPsi K n hn ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 3 := by
  rw [mem_IAut_iff_of]; intro i; by_cases hi : i = ⟨0, by omega⟩
  · subst hi; rw [ozkurtEkiciPsi_apply_zero, add_sub_cancel_left]
    exact Submodule.mem_iSup_of_mem 4
      (Submodule.mem_iSup_of_mem (by decide : 3 < 4) (ozkurtEkiciTerm_mem_homogeneous_four K n hn))
  · rw [ozkurtEkiciPsi_apply_ne_zero K n hn hi, sub_self]
    exact (tailSubmodule K (Fin n) 3).zero_mem

private lemma foxDeriv_lie_of_of {R X : Type*} [CommRing R] [DecidableEq X] (a b j : X) :
    foxDeriv j ⁅of R a, of R b⁆ =
      (if b = j then MvPolynomial.X a else 0) - (if a = j then MvPolynomial.X b else 0) := by
  rw [foxDeriv_lie, shmelkinHom_of, shmelkinHom_of, finsuppToMvPolynomial_single,
    finsuppToMvPolynomial_single, one_smul, one_smul, foxDeriv_of, foxDeriv_of]
  split_ifs <;> simp

private lemma foxDeriv_lie_of_lie_of_of {R X : Type*} [CommRing R] [DecidableEq X]
    (a b c j : X) :
    foxDeriv j ⁅of R a, ⁅of R b, of R c⁆⁆ =
      (if c = j then MvPolynomial.X a * MvPolynomial.X b else 0) -
        (if b = j then MvPolynomial.X a * MvPolynomial.X c else 0) := by
  have hy0 : (shmelkinHom R X ⁅of R b, of R c⁆).yPart = 0 :=
    (mem_derivedSeries_one_iff_yPart_eq_zero _).1 (lie_mem_derivedSeries_one _ _)
  rw [foxDeriv_lie, hy0, map_zero, zero_mul, sub_zero, shmelkinHom_of,
    finsuppToMvPolynomial_single, one_smul, foxDeriv_lie_of_of, mul_sub]
  split_ifs <;> simp

/-- Explicit metabelian Fox Jacobian perturbation `J(ψ) - 1` of `ozkurtEkiciPsi K n hn`. -/
theorem jacobian_ozkurtEkiciPsi_sub_one (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    (i j : Fin n) :
    (jacobian (ozkurtEkiciPsi K n hn).toLieHom - 1) i j =
      if i = ⟨0, by omega⟩ then
        (if j = ⟨1, by omega⟩ then
          MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨2, by omega⟩ *
            MvPolynomial.X ⟨3, by omega⟩
        else if j = ⟨2, by omega⟩ then
          -(MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ *
            MvPolynomial.X ⟨3, by omega⟩)
        else 0)
      else 0 := by
  rw [Matrix.sub_apply, jacobian_apply, LieEquiv.coe_toLieHom, Matrix.one_apply]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; rw [ite_eq_left rfl, ozkurtEkiciPsi_apply_zero, foxDeriv_add, foxDeriv_of]
    have hy0 : (shmelkinHom K (Fin n)
        ⁅of K (⟨0, by omega⟩ : Fin n),
          ⁅of K (⟨1, by omega⟩ : Fin n), of K (⟨2, by omega⟩ : Fin n)⁆⁆).yPart = 0 :=
      (mem_derivedSeries_one_iff_yPart_eq_zero _).1 (lie_mem_derivedSeries_one _ _)
    rw [foxDeriv_lie, hy0, map_zero, zero_mul, zero_sub, shmelkinHom_of,
      finsuppToMvPolynomial_single, one_smul, foxDeriv_lie_of_lie_of_of]
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    by_cases hj0 : (⟨0, by omega⟩ : Fin n) = j
    · subst hj0; simp
    · by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1; simp only [hj0, h12.symm, ↓reduceIte, zero_sub, mul_neg, neg_neg]; ring
      · by_cases hj2 : j = ⟨2, by omega⟩
        · subst hj2; simp only [hj0, hj1, h12, ↓reduceIte, sub_zero]; ring
        · simp [hj0, hj1, hj2, eq_comm]
  · rw [ite_eq_right hi, ozkurtEkiciPsi_apply_ne_zero K n hn hi, foxDeriv_of, sub_self]

end TargetAutomorphism

/-! ### 3. Elementary shears, shear commutators, and Jacobian perturbation calculus -/

section ShearCommutators

open FreeMetabelianLie

/-- The Lie subalgebra `[Mₙ, Mₙ] ∩ ⟨xⱼ | j ≠ r⟩` of valid nonlinear shear increments at `r`. -/
noncomputable abbrev ShearGenerator (K : Type*) [CommRing K] (n : ℕ) (r : Fin n) :
    LieSubalgebra K (FreeMetabelianLie K (Fin n)) :=
  (LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1 :
      LieSubalgebra K (FreeMetabelianLie K (Fin n))) ⊓
    LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin n))
      (FreeMetabelianLie.of K '' {j : Fin n | j ≠ r})

/-- Elementary nonlinear shear automorphism `xᵣ ↦ xᵣ + u`, fixing `xⱼ` for `j ≠ r`. -/
noncomputable def elemShear {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n) :=
  elemLieEquiv r 1 ⟨u.1, u.2.2⟩

/-- Group commutator `[p₁, p₂] = p₁ * p₂ * p₁⁻¹ * p₂⁻¹` of two elementary shears. -/
noncomputable def commShear {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (r₂ : Fin n) (v : ShearGenerator K n r₂) :
    FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n) :=
  elemShear r₁ u * elemShear r₂ v * (elemShear r₁ u)⁻¹ * (elemShear r₂ v)⁻¹

/-- Iterated commutator `[p₀, [p₁, p₂]] = p₀ * [p₁, p₂] * p₀⁻¹ * [p₁, p₂]⁻¹` of three shears. -/
noncomputable def commShear3 {K : Type*} [CommRing K] {n : ℕ}
    (r₀ : Fin n) (u₀ : ShearGenerator K n r₀) (r₁ : Fin n) (u₁ : ShearGenerator K n r₁)
    (r₂ : Fin n) (u₂ : ShearGenerator K n r₂) :
    FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n) :=
  elemShear r₀ u₀ * commShear r₁ u₁ r₂ u₂ * (elemShear r₀ u₀)⁻¹ * (commShear r₁ u₁ r₂ u₂)⁻¹

private lemma elemShear_mem_TAut {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) : elemShear r u ∈ TAut K (Fin n) :=
  FreeMetabelianLie.elemLieEquiv_mem_TAut r 1 ⟨u.1, u.2.2⟩
private lemma commShear_mem_TAut {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (r₂ : Fin n) (v : ShearGenerator K n r₂) :
    commShear r₁ u r₂ v ∈ TAut K (Fin n) :=
  mul_mem (mul_mem (mul_mem (elemShear_mem_TAut r₁ u) (elemShear_mem_TAut r₂ v))
    (inv_mem (elemShear_mem_TAut r₁ u))) (inv_mem (elemShear_mem_TAut r₂ v))
private lemma commShear3_mem_TAut {K : Type*} [CommRing K] {n : ℕ}
    (r₀ : Fin n) (u₀ : ShearGenerator K n r₀) (r₁ : Fin n) (u₁ : ShearGenerator K n r₁)
    (r₂ : Fin n) (u₂ : ShearGenerator K n r₂) :
    commShear3 r₀ u₀ r₁ u₁ r₂ u₂ ∈ TAut K (Fin n) :=
  mul_mem (mul_mem (mul_mem (elemShear_mem_TAut r₀ u₀) (commShear_mem_TAut r₁ u₁ r₂ u₂))
    (inv_mem (elemShear_mem_TAut r₀ u₀))) (inv_mem (commShear_mem_TAut r₁ u₁ r₂ u₂))

private lemma elemShear_inv {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) : (elemShear r u)⁻¹ = elemShear r (-u) := by
  refine LieEquiv.ext fun x ↦ DFunLike.congr_fun (hom_ext fun j ↦ ?_) x
  change ((elemLieEquiv r 1 ⟨u.1, u.2.2⟩)⁻¹ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ _) (of K j) =
    elemLieEquiv r 1 ⟨(-u).1, (-u).2.2⟩ (of K j)
  rw [elemLieEquiv_inv]; by_cases hj : j = r <;> simp [hj]

private lemma elemShear_mem_IAut_one {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) :
    elemShear r u ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 := by
  rw [mem_IAut_iff_of, tailSubmodule_one]; intro j; by_cases hj : j = r
  · subst hj; change elemLieEquiv j 1 ⟨u.1, u.2.2⟩ (of K j) - of K j ∈ _
    rw [elemLieEquiv_apply_same]; simpa using u.2.1
  · change elemLieEquiv r 1 ⟨u.1, u.2.2⟩ (of K j) - of K j ∈ _
    rw [elemLieEquiv_apply_ne hj, sub_self]; exact LieSubmodule.zero_mem _

private lemma commShear_mem_IAut_one {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (r₂ : Fin n) (v : ShearGenerator K n r₂) :
    commShear r₁ u r₂ v ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 :=
  mul_mem (mul_mem (mul_mem (elemShear_mem_IAut_one r₁ u) (elemShear_mem_IAut_one r₂ v))
    (inv_mem (elemShear_mem_IAut_one r₁ u))) (inv_mem (elemShear_mem_IAut_one r₂ v))
private lemma commShear3_mem_IAut_one {K : Type*} [CommRing K] {n : ℕ}
    (r₀ : Fin n) (u₀ : ShearGenerator K n r₀) (r₁ : Fin n) (u₁ : ShearGenerator K n r₁)
    (r₂ : Fin n) (u₂ : ShearGenerator K n r₂) :
    commShear3 r₀ u₀ r₁ u₁ r₂ u₂ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 :=
  mul_mem (mul_mem (mul_mem (elemShear_mem_IAut_one r₀ u₀) (commShear_mem_IAut_one r₁ u₁ r₂ u₂))
    (inv_mem (elemShear_mem_IAut_one r₀ u₀))) (inv_mem (commShear_mem_IAut_one r₁ u₁ r₂ u₂))

private noncomputable def singleRow {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (v : Fin n → MvPolynomial (Fin n) K) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  Matrix.of fun i j ↦ if i = r then v j else 0
private lemma singleRow_apply {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (v : Fin n → MvPolynomial (Fin n) K) (i j : Fin n) :
    singleRow r v i j = if i = r then v j else 0 := rfl

private lemma singleRow_mul_singleRow {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : Fin n → MvPolynomial (Fin n) K)
    (r₂ : Fin n) (v : Fin n → MvPolynomial (Fin n) K) :
    singleRow r₁ u * singleRow r₂ v = singleRow r₁ (fun j ↦ u r₂ * v j) := by
  apply Matrix.ext; intro i j; simp only [Matrix.mul_apply, singleRow_apply]
  by_cases hi : i = r₁
  · subst hi; rw [ite_eq_left rfl, Finset.sum_eq_single r₂]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ r₂) h
  · simp [hi]

private lemma jacobian_elemShear {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) :
    jacobian (elemShear r u).toLieHom = 1 + singleRow r (fun j ↦ foxDeriv j u.1) := by
  apply Matrix.ext; intro i j
  simp only [jacobian_apply, LieEquiv.coe_toLieHom, Matrix.add_apply, Matrix.one_apply,
    singleRow_apply]
  by_cases hi : i = r
  · subst hi; simp [elemShear, foxDeriv_add, foxDeriv_of]
  · simp [elemShear, hi, foxDeriv_of]

private lemma jacobian_elemShear_inv {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) :
    jacobian ((elemShear r u)⁻¹).toLieHom = 1 - singleRow r (fun j ↦ foxDeriv j u.1) := by
  rw [elemShear_inv, jacobian_elemShear, sub_eq_add_neg]; congr 1; apply Matrix.ext; intro i j
  change (if i = r then foxDeriv j (-u.1) else 0) = -(if i = r then foxDeriv j u.1 else 0)
  rw [foxDeriv_neg]; split_ifs <;> simp

private lemma shearRow_sq_eq_zero {K : Type*} [CommRing K] {n : ℕ} (r : Fin n)
    (u : ShearGenerator K n r) :
    singleRow r (fun j ↦ foxDeriv j u.1) * singleRow r (fun j ↦ foxDeriv j u.1) = 0 := by
  rw [singleRow_mul_singleRow, foxDeriv_eq_zero_of_mem_lieSpan_of (by simp) u.2.2]
  apply Matrix.ext; intro i j; simp [singleRow_apply]

private def matTail {K : Type*} [CommRing K] {n : ℕ} (k : ℕ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)) : Prop :=
  ∀ i j : Fin n, polyTail k (M i j)
private lemma matTail_add {K : Type*} [CommRing K] {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)} (hA : matTail k A) (hB : matTail k B) :
    matTail k (A + B) := fun i j ↦ polyTail_add (hA i j) (hB i j)
private lemma matTail_sub {K : Type*} [CommRing K] {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)} (hA : matTail k A) (hB : matTail k B) :
    matTail k (A - B) := fun i j ↦ polyTail_sub (hA i j) (hB i j)
private lemma matTail_neg {K : Type*} [CommRing K] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)} (hA : matTail k A) :
    matTail k (-A) := fun i j ↦ polyTail_neg (hA i j)
private lemma matTail_mono {K : Type*} [CommRing K] {n k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)} (hA : matTail k₂ A) :
    matTail k₁ A := fun i j ↦ polyTail_mono hle (hA i j)
private lemma matTail_mul {K : Type*} [CommRing K] {n k₁ k₂ : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)}
    (hA : matTail k₁ A) (hB : matTail k₂ B) : matTail (k₁ + k₂) (A * B) :=
  fun i j ↦ polyTail_sum Finset.univ _ fun m _ ↦ polyTail_mul (hA i m) (hB m j)

private lemma comm_nilpotent_expansion {R : Type*} [Ring R] {A B : R}
    (hA : A * A = 0) (hB : B * B = 0) :
    (1 - B) * (1 - A) * (1 + B) * (1 + A) =
      1 + (B * A - A * B) - A * B * A + B * A * B + B * A * B * A := by
  have hBA_A : B * A * A = 0 := by rw [mul_assoc, hA, mul_zero]
  have hAB_B : A * B * B = 0 := by rw [mul_assoc, hB, mul_zero]
  have hBAB_B : B * A * B * B = 0 := by rw [mul_assoc, hB, mul_zero]
  have hABA_A : A * B * A * A = 0 := by rw [mul_assoc, hA, mul_zero]
  noncomm_ring [hA, hB, hBA_A, hAB_B, hBAB_B, hABA_A]

private lemma conj_one_add_of_sq_zero {R : Type*} [Ring R] (X A : R) (hA : A * A = 0) :
    (1 - A) * ((1 + X) * (1 + A)) = 1 + X + X * A - A * X - A * X * A := by
  have hXA : X * A * A = 0 := by rw [mul_assoc, hA, mul_zero]
  noncomm_ring [hA, hXA]

private lemma jacobian_commShear_eq {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (r₂ : Fin n) (v : ShearGenerator K n r₂) :
    let A := singleRow r₁ (fun j ↦ foxDeriv j u.1)
    let B := singleRow r₂ (fun j ↦ foxDeriv j v.1)
    jacobian (commShear r₁ u r₂ v).toLieHom =
      1 + (B * A - A * B) - A * B * A + B * A * B + B * A * B * A := by
  intro A B; have hp1 := elemShear_mem_IAut_one r₁ u
  have hp12 := mul_mem hp1 (elemShear_mem_IAut_one r₂ v)
  change jacobian ((elemShear r₁ u * elemShear r₂ v * (elemShear r₁ u)⁻¹ *
      (elemShear r₂ v)⁻¹ : _).toLieHom) = _
  rw [jacobian_mul_of_mem_IAut (mul_mem hp12 (inv_mem hp1)), jacobian_mul_of_mem_IAut hp12,
    jacobian_mul_of_mem_IAut hp1, jacobian_elemShear, jacobian_elemShear,
    jacobian_elemShear_inv, jacobian_elemShear_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact comm_nilpotent_expansion (shearRow_sq_eq_zero r₁ u) (shearRow_sq_eq_zero r₂ v)

private lemma commShear_inv_eq {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (r₂ : Fin n) (v : ShearGenerator K n r₂) :
    (commShear r₁ u r₂ v)⁻¹ = commShear r₂ v r₁ u := by simp only [commShear]; group

private lemma shearRow_matTail {K : Type*} [CommRing K] {n d : ℕ}
    (r : Fin n) (u : ShearGenerator K n r) (hu : u.1 ∈ homogeneousSubmodule K (Fin n) d) :
    matTail (d - 1) (singleRow r (fun j ↦ foxDeriv j u.1)) := fun i j ↦ by
  rw [singleRow_apply]; split_ifs
  · exact polyTail_of_polyHomog le_rfl (foxDeriv_mem_homogeneousSubmodule_polyHomog hu j)
  · exact polyTail_zero _

private lemma jacobian_commShear_approx_gen {K : Type*} [CommRing K] {n d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hsum : d₁ + d₂ = 5)
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (hu : u.1 ∈ homogeneousSubmodule K (Fin n) d₁)
    (r₂ : Fin n) (v : ShearGenerator K n r₂) (hv : v.1 ∈ homogeneousSubmodule K (Fin n) d₂) :
    let A := singleRow r₁ (fun j ↦ foxDeriv j u.1)
    let B := singleRow r₂ (fun j ↦ foxDeriv j v.1)
    matTail 4 (jacobian (commShear r₁ u r₂ v).toLieHom - (1 + (B * A - A * B))) ∧
      matTail 3 (B * A - A * B) := by
  intro A B; have hA := shearRow_matTail r₁ u hu; have hB := shearRow_matTail r₂ v hv
  refine ⟨?_, matTail_sub (matTail_mono (by omega) (matTail_mul hB hA))
    (matTail_mono (by omega) (matTail_mul hA hB))⟩
  rw [jacobian_commShear_eq, show (1 + (B * A - A * B) - A * B * A + B * A * B + B * A * B * A) -
    (1 + (B * A - A * B)) = -(A * B * A) + B * A * B + B * A * B * A by abel]
  exact matTail_add (matTail_add (matTail_neg
    (matTail_mono (by omega) (matTail_mul (matTail_mul hA hB) hA)))
    (matTail_mono (by omega) (matTail_mul (matTail_mul hB hA) hB)))
    (matTail_mono (by omega) (matTail_mul (matTail_mul (matTail_mul hB hA) hB) hA))

private lemma jacobian_commShear_inv_approx {K : Type*} [CommRing K] {n : ℕ}
    (r₁ : Fin n) (u : ShearGenerator K n r₁) (hu : u.1 ∈ homogeneousSubmodule K (Fin n) 2)
    (r₂ : Fin n) (v : ShearGenerator K n r₂) (hv : v.1 ∈ homogeneousSubmodule K (Fin n) 3) :
    let A := singleRow r₁ (fun j ↦ foxDeriv j u.1)
    let B := singleRow r₂ (fun j ↦ foxDeriv j v.1)
    matTail 4 (jacobian ((commShear r₁ u r₂ v)⁻¹).toLieHom - (1 + (A * B - B * A))) ∧
      matTail 3 (A * B - B * A) := by
  rw [commShear_inv_eq]
  exact jacobian_commShear_approx_gen (by decide) (by decide) rfl r₂ v hv r₁ u hu

private lemma jacobian_commShear3_approx {K : Type*} [CommRing K] {n : ℕ}
    (r₀ : Fin n) (u₀ : ShearGenerator K n r₀) (hu₀ : u₀.1 ∈ homogeneousSubmodule K (Fin n) 2)
    (r₁ : Fin n) (u₁ : ShearGenerator K n r₁) (hu₁ : u₁.1 ∈ homogeneousSubmodule K (Fin n) 2)
    (r₂ : Fin n) (u₂ : ShearGenerator K n r₂) (hu₂ : u₂.1 ∈ homogeneousSubmodule K (Fin n) 2) :
    let A₀ := singleRow r₀ (fun j ↦ foxDeriv j u₀.1)
    let A₁ := singleRow r₁ (fun j ↦ foxDeriv j u₁.1)
    let A₂ := singleRow r₂ (fun j ↦ foxDeriv j u₂.1)
    let W := A₂ * A₁ - A₁ * A₂
    matTail 4 (jacobian (commShear3 r₀ u₀ r₁ u₁ r₂ u₂).toLieHom - (1 + (W * A₀ - A₀ * W))) ∧
      matTail 3 (W * A₀ - A₀ * W) := by
  intro A₀ A₁ A₂ W
  have hA₀ := shearRow_matTail r₀ u₀ hu₀; have hA₁ := shearRow_matTail r₁ u₁ hu₁
  have hA₂ := shearRow_matTail r₂ u₂ hu₂
  have hW : matTail 2 W := matTail_sub (matTail_mul hA₂ hA₁) (matTail_mul hA₁ hA₂)
  refine ⟨?_, matTail_sub (matTail_mul hW hA₀) (matTail_mul hA₀ hW)⟩
  have hp0 := elemShear_mem_IAut_one r₀ u₀
  have hp0q := mul_mem hp0 (commShear_mem_IAut_one r₁ u₁ r₂ u₂)
  change matTail 4 (jacobian ((elemShear r₀ u₀ * commShear r₁ u₁ r₂ u₂ *
      (elemShear r₀ u₀)⁻¹ * (commShear r₁ u₁ r₂ u₂)⁻¹ : _).toLieHom) - _)
  rw [jacobian_mul_of_mem_IAut (mul_mem hp0q (inv_mem hp0)), jacobian_mul_of_mem_IAut hp0q,
    jacobian_mul_of_mem_IAut hp0, commShear_inv_eq, jacobian_commShear_eq, jacobian_commShear_eq,
    jacobian_elemShear, jacobian_elemShear_inv]
  set C := A₁ * A₂ * A₁ - A₂ * A₁ * A₂
  set E₁ := A₂ * A₁ * A₂ * A₁; set E₂ := A₁ * A₂ * A₁ * A₂
  have hC : matTail 3 C :=
    matTail_sub (matTail_mul (matTail_mul hA₁ hA₂) hA₁) (matTail_mul (matTail_mul hA₂ hA₁) hA₂)
  have hE₁ : matTail 4 E₁ := matTail_mul (matTail_mul (matTail_mul hA₂ hA₁) hA₂) hA₁
  have hE₂ : matTail 4 E₂ := matTail_mul (matTail_mul (matTail_mul hA₁ hA₂) hA₁) hA₂
  set X := W - C + E₁; set Y := -W + C + E₂
  rw [show 1 + (A₁ * A₂ - A₂ * A₁) - A₂ * A₁ * A₂ + A₁ * A₂ * A₁ + A₁ * A₂ * A₁ * A₂ =
      1 + Y by simp only [Y, W, C, E₂]; abel,
    show 1 + (A₂ * A₁ - A₁ * A₂) - A₁ * A₂ * A₁ + A₂ * A₁ * A₂ + A₂ * A₁ * A₂ * A₁ =
      1 + X by simp only [X, W, C, E₁]; abel]
  change matTail 4 ((1 + Y) * ((1 - A₀) * ((1 + X) * (1 + A₀))) - (1 + (W * A₀ - A₀ * W)))
  rw [conj_one_add_of_sq_zero X A₀ (shearRow_sq_eq_zero r₀ u₀),
    show (1 + Y) * (1 + X + X * A₀ - A₀ * X - A₀ * X * A₀) - (1 + (W * A₀ - A₀ * W)) =
      (E₁ + E₂) - (C * A₀ - A₀ * C) + (E₁ * A₀ - A₀ * E₁) - A₀ * X * A₀ +
        Y * X + Y * X * A₀ - Y * A₀ * X - Y * A₀ * X * A₀ by simp only [X, Y]; noncomm_ring]
  have hY : matTail 2 Y := matTail_add (matTail_add (matTail_neg hW) (matTail_mono (by decide) hC))
    (matTail_mono (by decide) hE₂)
  have hX : matTail 2 X := matTail_add (matTail_sub hW (matTail_mono (by decide) hC))
    (matTail_mono (by decide) hE₁)
  exact matTail_sub (matTail_sub (matTail_add (matTail_add (matTail_sub (matTail_add
    (matTail_sub (matTail_add hE₁ hE₂) (matTail_sub (matTail_mul hC hA₀) (matTail_mul hA₀ hC)))
    (matTail_sub (matTail_mono (by decide : 4 ≤ 5) (matTail_mul hE₁ hA₀))
      (matTail_mono (by decide : 4 ≤ 5) (matTail_mul hA₀ hE₁))))
    (matTail_mul (matTail_mul hA₀ hX) hA₀)) (matTail_mul hY hX))
    (matTail_mono (by decide : 4 ≤ 5) (matTail_mul (matTail_mul hY hX) hA₀)))
    (matTail_mono (by decide : 4 ≤ 5) (matTail_mul (matTail_mul hY hA₀) hX)))
    (matTail_mono (by decide : 4 ≤ 6) (matTail_mul (matTail_mul (matTail_mul hY hA₀) hX) hA₀))

private lemma jacobian_mul_approx {K : Type*} [CommRing K] {n : ℕ}
    {φ ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)}
    (hφ1 : φ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1)
    {D₁ D₂ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)}
    (hφ : matTail 4 (jacobian φ.toLieHom - (1 + D₁))) (hD₁ : matTail 3 D₁)
    (hψ : matTail 4 (jacobian ψ.toLieHom - (1 + D₂))) (hD₂ : matTail 3 D₂) :
    matTail 4 (jacobian (φ * ψ).toLieHom - (1 + (D₁ + D₂))) ∧ matTail 3 (D₁ + D₂) := by
  refine ⟨?_, matTail_add hD₁ hD₂⟩
  rw [jacobian_mul_of_mem_IAut hφ1]
  set E₁ := jacobian φ.toLieHom - (1 + D₁); set E₂ := jacobian ψ.toLieHom - (1 + D₂)
  rw [show jacobian φ.toLieHom = 1 + D₁ + E₁ by simp [E₁],
    show jacobian ψ.toLieHom = 1 + D₂ + E₂ by simp [E₂],
    show (1 + D₂ + E₂) * (1 + D₁ + E₁) - (1 + (D₁ + D₂)) =
      E₁ + E₂ + D₂ * D₁ + D₂ * E₁ + E₂ * D₁ + E₂ * E₁ by noncomm_ring]
  exact matTail_add (matTail_add (matTail_add (matTail_add (matTail_add hφ hψ)
    (matTail_mono (by decide : 4 ≤ 6) (matTail_mul hD₂ hD₁)))
    (matTail_mono (by decide : 4 ≤ 7) (matTail_mul hD₂ hφ)))
    (matTail_mono (by decide : 4 ≤ 7) (matTail_mul hψ hD₁)))
    (matTail_mono (by decide : 4 ≤ 8) (matTail_mul hψ hφ))

end ShearCommutators

/-! ### 4. Explicit tame approximations (`5 ≤ n` over any `CommRing` and `n = 4` with `IsUnit 3`) -/

section TameApproximations

open FreeMetabelianLie

private noncomputable def mkShear2 (K : Type*) [CommRing K] {n : ℕ} (r a b : Fin n)
    (c : K) (har : a ≠ r) (hbr : b ≠ r) : ShearGenerator K n r :=
  ⟨c • ⁅of K a, of K b⁆, Submodule.smul_mem _ c (lie_mem_derivedSeries_one _ _),
    Submodule.smul_mem _ c (LieSubalgebra.lie_mem _
      (LieSubalgebra.subset_lieSpan ⟨a, har, rfl⟩) (LieSubalgebra.subset_lieSpan ⟨b, hbr, rfl⟩))⟩

private noncomputable def mkShear3 (K : Type*) [CommRing K] {n : ℕ} (r a b c : Fin n)
    (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r) : ShearGenerator K n r :=
  ⟨⁅of K a, ⁅of K b, of K c⁆⁆, lie_mem_derivedSeries_one _ _,
    LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan ⟨a, har, rfl⟩)
      (LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan ⟨b, hbr, rfl⟩)
        (LieSubalgebra.subset_lieSpan ⟨c, hcr, rfl⟩))⟩

private lemma mkShear2_mem_homog (K : Type*) [CommRing K] {n : ℕ} (r a b : Fin n)
    (c : K) (har : a ≠ r) (hbr : b ≠ r) :
    (mkShear2 K r a b c har hbr).1 ∈ homogeneousSubmodule K (Fin n) 2 :=
  Submodule.smul_mem _ c
    (SetLike.GradedBracket.bracket_mem (of_mem_homogeneous_one a) (of_mem_homogeneous_one b))

private lemma mkShear3_mem_homog (K : Type*) [CommRing K] {n : ℕ} (r a b c : Fin n)
    (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r) :
    (mkShear3 K r a b c har hbr hcr).1 ∈ homogeneousSubmodule K (Fin n) 3 :=
  SetLike.GradedBracket.bracket_mem (of_mem_homogeneous_one a)
    (SetLike.GradedBracket.bracket_mem (of_mem_homogeneous_one b) (of_mem_homogeneous_one c))

/-- For `5 ≤ n` and **any** commutative ring `K` (arbitrary characteristic, including `char K = 3`),
there exists an explicit tame automorphism `φ̄ = c₁ * c₂⁻¹ * c₃` in
`TAut K (Fin n) ⊓ IAut K (FreeMetabelianLie K (Fin n)) 3` such that
`φ̄⁻¹ * ozkurtEkiciPsi K n (by omega) ∈ IAut K (FreeMetabelianLie K (Fin n)) 4`. -/
theorem exists_tame_approx_ozkurtEkiciPsi_of_five_le (K : Type*) [CommRing K]
    (n : ℕ) (hn : 5 ≤ n) :
    ∃ φ_bar ∈ TAut K (Fin n) ⊓ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 3,
      φ_bar⁻¹ * ozkurtEkiciPsi K n (by omega) ∈
        LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 4 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let u1 := mkShear2 K i4 i0 i1 1 (by simp [i0, i4]) (by simp [i1, i4])
  let v1 := mkShear3 K i0 i3 i2 i4 (by simp [i3, i0]) (by simp [i2, i0]) (by simp [i4, i0])
  let u2 := mkShear2 K i4 i0 i2 1 (by simp [i0, i4]) (by simp [i2, i4])
  let v2 := mkShear3 K i0 i3 i1 i4 (by simp [i3, i0]) (by simp [i1, i0]) (by simp [i4, i0])
  let u3 := mkShear2 K i4 i0 i3 1 (by simp [i0, i4]) (by simp [i3, i4])
  let v3 := mkShear3 K i0 i4 i1 i2 (by simp [i4, i0]) (by simp [i1, i0]) (by simp [i2, i0])
  let sr := fun (r : Fin n) (u : ShearGenerator K n r) ↦ singleRow r (fun j ↦ foxDeriv j u.1)
  set D := ((sr i0 v1 * sr i4 u1 - sr i4 u1 * sr i0 v1) +
    (sr i4 u2 * sr i0 v2 - sr i0 v2 * sr i4 u2)) + (sr i0 v3 * sr i4 u3 - sr i4 u3 * sr i0 v3)
  have hD_eq : D = jacobian (ozkurtEkiciPsi K n (by omega)).toLieHom - 1 := by
    apply Matrix.ext; intro i j; rw [jacobian_ozkurtEkiciPsi_sub_one]
    simp only [D, sr, singleRow_mul_singleRow, Matrix.add_apply, Matrix.sub_apply, singleRow_apply]
    by_cases hi0 : i = i0
    · subst hi0
      simp only [u1, v1, u2, v2, u3, v3, mkShear2, mkShear3, one_smul, foxDeriv_lie_of_of,
        foxDeriv_lie_of_lie_of_of, i0, i1, i2, i3, i4, Fin.ext_iff, Nat.reduceEqDiff,
        ↓reduceIte, sub_zero]
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ 4 ≤ j.1) with
        hj | hj | hj | hj | hj
      · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
      · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
      · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
      · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
      · simp only [show 0 ≠ j.1 by omega, show 1 ≠ j.1 by omega, show 2 ≠ j.1 by omega,
          show 3 ≠ j.1 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 by omega, ↓reduceIte]; ring
    · by_cases hi4 : i = i4
      · subst hi4
        simp only [u1, v1, u2, v2, u3, v3, mkShear2, mkShear3, one_smul, foxDeriv_lie_of_of,
          foxDeriv_lie_of_lie_of_of, i0, i1, i2, i3, i4, Fin.ext_iff, Nat.reduceEqDiff,
          ↓reduceIte, zero_sub]
        rcases (by omega : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 ∨ (j.1 ≠ 1 ∧ j.1 ≠ 2 ∧ j.1 ≠ 4)) with
          hj | hj | hj | ⟨hj1, hj2, hj4⟩
        · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
        · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
        · simp only [hj, Nat.reduceEqDiff, ↓reduceIte]; ring
        · simp only [hj1.symm, hj2.symm, hj4.symm, ↓reduceIte]; ring
      · have hi0' : i ≠ ⟨0, by omega⟩ := hi0
        simp only [hi0, hi0', hi4, ↓reduceIte, sub_zero, add_zero]
  let φ_bar := commShear i4 u1 i0 v1 * (commShear i4 u2 i0 v2)⁻¹ * commShear i4 u3 i0 v3
  have hc1_app := jacobian_commShear_approx_gen (by decide) (by decide) rfl
    i4 u1 (mkShear2_mem_homog K _ _ _ _ _ _) i0 v1 (mkShear3_mem_homog K _ _ _ _ _ _ _)
  have hc2_app := jacobian_commShear_inv_approx i4 u2 (mkShear2_mem_homog K _ _ _ _ _ _)
    i0 v2 (mkShear3_mem_homog K _ _ _ _ _ _ _)
  have hc3_app := jacobian_commShear_approx_gen (by decide) (by decide) rfl
    i4 u3 (mkShear2_mem_homog K _ _ _ _ _ _) i0 v3 (mkShear3_mem_homog K _ _ _ _ _ _ _)
  have hc1_1 := commShear_mem_IAut_one i4 u1 i0 v1
  have hc2_1 := inv_mem (commShear_mem_IAut_one i4 u2 i0 v2)
  have h12_app := jacobian_mul_approx hc1_1 hc1_app.1 hc1_app.2 hc2_app.1 hc2_app.2
  have h123_app := jacobian_mul_approx (mul_mem hc1_1 hc2_1) h12_app.1 h12_app.2
    hc3_app.1 hc3_app.2
  have hφ_tame : φ_bar ∈ TAut K (Fin n) :=
    mul_mem (mul_mem (commShear_mem_TAut _ _ _ _) (inv_mem (commShear_mem_TAut _ _ _ _)))
      (commShear_mem_TAut _ _ _ _)
  have hφ_1 : φ_bar ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 :=
    mul_mem (mul_mem hc1_1 hc2_1) (commShear_mem_IAut_one i4 u3 i0 v3)
  have hφ_3 : φ_bar ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 3 := by
    rw [mem_IAut_iff_jacobian_sub_one_polyTail (by decide) hφ_1,
      show jacobian φ_bar.toLieHom - 1 = (jacobian φ_bar.toLieHom - (1 + D)) + D by abel]
    exact matTail_add (matTail_mono (by decide : 3 ≤ 4) h123_app.1) h123_app.2
  refine ⟨φ_bar, ⟨hφ_tame, hφ_3⟩, ?_⟩
  rw [inv_mul_mem_IAut_iff_jacobian_sub_polyTail (by decide) hφ_1
    (LieEquiv.IAut_antitone (by decide : 1 ≤ 3) (ozkurtEkiciPsi_mem_IAut_three K n (by omega))),
    show jacobian φ_bar.toLieHom - jacobian (ozkurtEkiciPsi K n (by omega)).toLieHom =
      jacobian φ_bar.toLieHom - (1 + D) by rw [hD_eq]; abel]
  exact h123_app.1

/-- For `n = 4` and any commutative ring `K` in which `3` is invertible (in particular, any field
`K` with `char K ≠ 3`, including `char K = 2`), there exists an explicit `4`-commutator product
`φ̄ = g₁⁻¹ * g₂⁻¹ * g₃ * g₄` in `TAut K (Fin 4) ⊓ IAut K (FreeMetabelianLie K (Fin 4)) 3`
satisfying `φ̄⁻¹ * ozkurtEkiciPsi K 4 (by omega) ∈ IAut K (FreeMetabelianLie K (Fin 4)) 4`. -/
theorem exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three (K : Type*) [CommRing K]
    (h3 : IsUnit (3 : K)) :
    ∃ φ_bar ∈ TAut K (Fin 4) ⊓ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 3,
      φ_bar⁻¹ * ozkurtEkiciPsi K 4 (by omega) ∈
        LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 4 := by
  obtain ⟨u_three, hu_three⟩ := h3; let inv3 : K := ↑u_three⁻¹
  have h3_inv3 : (3 : K) * inv3 = 1 := by rw [← hu_three]; exact Units.mul_inv u_three
  let u1 := mkShear2 K (2 : Fin 4) 0 3 inv3 (by decide) (by decide)
  let v1 := mkShear3 K (0 : Fin 4) 2 1 2 (by decide) (by decide) (by decide)
  let u2 := mkShear2 K (3 : Fin 4) 0 2 (2 * inv3) (by decide) (by decide)
  let v2 := mkShear3 K (0 : Fin 4) 3 1 3 (by decide) (by decide) (by decide)
  let s30 := mkShear2 K (0 : Fin 4) 1 2 inv3 (by decide) (by decide)
  let s31 := mkShear2 K (1 : Fin 4) 0 2 1 (by decide) (by decide)
  let s32 := mkShear2 K (2 : Fin 4) 1 3 1 (by decide) (by decide)
  let s40 := mkShear2 K (0 : Fin 4) 1 3 (2 * inv3) (by decide) (by decide)
  let s41 := mkShear2 K (1 : Fin 4) 0 3 1 (by decide) (by decide)
  let s42 := mkShear2 K (3 : Fin 4) 1 2 1 (by decide) (by decide)
  let sr := fun (r : Fin 4) (u : ShearGenerator K 4 r) ↦ singleRow r (fun j ↦ foxDeriv j u.1)
  set D1 := sr 2 u1 * sr 0 v1 - sr 0 v1 * sr 2 u1
  set D2 := sr 3 u2 * sr 0 v2 - sr 0 v2 * sr 3 u2
  set W3 := sr 2 s32 * sr 1 s31 - sr 1 s31 * sr 2 s32; set D3 := W3 * sr 0 s30 - sr 0 s30 * W3
  set W4 := sr 3 s42 * sr 1 s41 - sr 1 s41 * sr 3 s42; set D4 := W4 * sr 0 s40 - sr 0 s40 * W4
  have hD_eq : ((D1 + D2) + D3) + D4 =
      jacobian (ozkurtEkiciPsi K 4 (by omega)).toLieHom - 1 := by
    have hsmul : ∀ (r : K) (p : MvPolynomial (Fin 4) K), r • p = MvPolynomial.C r * p :=
      fun _ _ ↦ MvPolynomial.smul_eq_C_mul _ _
    have h3_poly : (3 : MvPolynomial (Fin 4) K) * MvPolynomial.C inv3 = 1 := by
      rw [← map_ofNat MvPolynomial.C 3, ← map_mul, h3_inv3, map_one]
    apply Matrix.ext; intro i j; rw [jacobian_ozkurtEkiciPsi_sub_one]
    simp only [D1, D2, D3, D4, W3, W4, sr, sub_mul, mul_sub, singleRow_mul_singleRow,
      Matrix.add_apply, Matrix.sub_apply, singleRow_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
      Fin.reduceEq, ↓reduceIte, u1, v1, u2, v2, s30, s31, s32, s40, s41, s42, mkShear2, mkShear3,
      foxDeriv_smul, foxDeriv_lie_of_of, foxDeriv_lie_of_lie_of_of, hsmul, map_one, map_mul,
      map_ofNat]
    · ring
    · calc _ = ((3 : MvPolynomial (Fin 4) K) * MvPolynomial.C inv3) *
          (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3) := by ring
        _ = _ := by rw [h3_poly, one_mul]
    · calc _ = -(((3 : MvPolynomial (Fin 4) K) * MvPolynomial.C inv3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3)) := by ring
        _ = _ := by rw [h3_poly, one_mul]
    all_goals ring
  let φ_bar := (commShear 2 u1 0 v1)⁻¹ * (commShear 3 u2 0 v2)⁻¹ *
    commShear3 0 s30 1 s31 2 s32 * commShear3 0 s40 1 s41 3 s42
  have hg1_app := jacobian_commShear_inv_approx 2 u1 (mkShear2_mem_homog K _ _ _ _ _ _)
    0 v1 (mkShear3_mem_homog K _ _ _ _ _ _ _)
  have hg2_app := jacobian_commShear_inv_approx 3 u2 (mkShear2_mem_homog K _ _ _ _ _ _)
    0 v2 (mkShear3_mem_homog K _ _ _ _ _ _ _)
  have hg3_app := jacobian_commShear3_approx 0 s30 (mkShear2_mem_homog K _ _ _ _ _ _)
    1 s31 (mkShear2_mem_homog K _ _ _ _ _ _) 2 s32 (mkShear2_mem_homog K _ _ _ _ _ _)
  have hg4_app := jacobian_commShear3_approx 0 s40 (mkShear2_mem_homog K _ _ _ _ _ _)
    1 s41 (mkShear2_mem_homog K _ _ _ _ _ _) 3 s42 (mkShear2_mem_homog K _ _ _ _ _ _)
  have hg1_1 := inv_mem (commShear_mem_IAut_one 2 u1 0 v1)
  have hg2_1 := inv_mem (commShear_mem_IAut_one 3 u2 0 v2)
  have hg3_1 := commShear3_mem_IAut_one 0 s30 1 s31 2 s32
  have h12_app := jacobian_mul_approx hg1_1 hg1_app.1 hg1_app.2 hg2_app.1 hg2_app.2
  have h123_app := jacobian_mul_approx (mul_mem hg1_1 hg2_1) h12_app.1 h12_app.2
    hg3_app.1 hg3_app.2
  have h1234_app := jacobian_mul_approx (mul_mem (mul_mem hg1_1 hg2_1) hg3_1)
    h123_app.1 h123_app.2 hg4_app.1 hg4_app.2
  have hφ_tame : φ_bar ∈ TAut K (Fin 4) :=
    mul_mem (mul_mem (mul_mem (inv_mem (commShear_mem_TAut _ _ _ _))
      (inv_mem (commShear_mem_TAut _ _ _ _))) (commShear3_mem_TAut _ _ _ _ _ _))
      (commShear3_mem_TAut _ _ _ _ _ _)
  have hφ_1 : φ_bar ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 1 :=
    mul_mem (mul_mem (mul_mem hg1_1 hg2_1) hg3_1) (commShear3_mem_IAut_one 0 s40 1 s41 3 s42)
  have hφ_3 : φ_bar ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 3 := by
    rw [mem_IAut_iff_jacobian_sub_one_polyTail (by decide) hφ_1,
      show jacobian φ_bar.toLieHom - 1 =
        (jacobian φ_bar.toLieHom - (1 + (((D1 + D2) + D3) + D4))) +
          (((D1 + D2) + D3) + D4) by abel]
    exact matTail_add (matTail_mono (by decide : 3 ≤ 4) h1234_app.1) h1234_app.2
  refine ⟨φ_bar, ⟨hφ_tame, hφ_3⟩, ?_⟩
  rw [inv_mul_mem_IAut_iff_jacobian_sub_polyTail (by decide) hφ_1
    (LieEquiv.IAut_antitone (by decide : 1 ≤ 3) (ozkurtEkiciPsi_mem_IAut_three K 4 (by omega))),
    show jacobian φ_bar.toLieHom - jacobian (ozkurtEkiciPsi K 4 (by omega)).toLieHom =
      jacobian φ_bar.toLieHom - (1 + (((D1 + D2) + D3) + D4)) by rw [hD_eq]; abel]
  exact h1234_app.1

end TameApproximations

end Papers.arxiv_2401_07182

end
