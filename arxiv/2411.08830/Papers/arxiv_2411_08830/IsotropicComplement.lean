module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08830.ParityShift
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Isotropic Graded Complements for Homogeneous Nondegenerate Super-Symmetric Forms

Formalizes Appendix Proposition 3.10 (`proposicion 1s`) of *Homogeneous quadratic Lie super
algebras* (`arXiv:2411.08830v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Coordinate-free dual-pairing induction (`δ = 1`)**: Given a left-separating bilinear pairing
  `P : X →ₗ[F] Y →ₗ[F] F` between finite-dimensional vector spaces, every subspace `I ≤ X` admits
  an equidimensional subspace `A ≤ Y` paired nondegenerately with `I`, inducing an `F`-linear
  isomorphism `I ≃ₗ[F] Module.Dual F A`. Applying this to `I_0 ≤ 𝒢 0` against `𝒢 1` and
  `I_1 ≤ 𝒢 1` against `𝒢 0`, followed by the orthogonality adjustment
  `a₁ ↦ a₁ - ψ(a₁)` along `I_1`, produces a graded isotropic complement `A = A_0 ⊔ A'_1` in the
  odd case (`δ = 1`) over any field `F`.
- **Coordinate-free reflexive-form induction (`δ = 0`, `(2 : F) ≠ 0`)**: Over any field with
  `(2 : F) ≠ 0`, both the symmetric restriction `B|_{𝒢 0}` and the skew-symmetric restriction
  `B|_{𝒢 1}` admit equidimensional isotropic complements `A_0 ≤ 𝒢 0` and `A_1 ≤ 𝒢 1` whose direct
  sum `A = A_0 ⊔ A_1` satisfies all four conclusions of Proposition 3.10.
- **Main theorem (`exists_isotropic_graded_compl`)**: Over any field `F` satisfying
  `δ = 0 → (2 : F) ≠ 0` (without assuming algebraic closure of `F`), every graded isotropic
  subspace `I` of a finite-dimensional superspace `(G, 𝒢)` equipped with a nondegenerate,
  super-symmetric, parity-`δ` homogeneous bilinear form `B` admits a graded isotropic subspace `A`
  with `Module.finrank F A = Module.finrank F I`, `Disjoint A I`,
  `(B.restrict (A ⊔ I)).Nondegenerate`, and an even linear equivalence
  `e : ↥I ≃ₗ[F] Module.Dual F ↥A` (from `subGrading 𝒢 I` to
  `dualGrading (parityShift δ (subGrading 𝒢 A))`) satisfying `e x a = B x a`.
- **Characteristic-2 counterexample (`erratum_prop1s_char2_counterexample`)**: Over the
  algebraically closed field `AlgebraicClosure (ZMod 2)` of characteristic `2`, the standard
  even inner product `B((a, b), (c, d)) = a * c + b * d` on `G = F × F` with `I = F ∙ (1, 1)`
  admits no isotropic complement `A` disjoint from `I` of dimension `1`.

## Main declarations

- `Papers.arxiv_2411_08830.exists_nondegenerate_pairing_submodule`: inductive construction of
  an equidimensional nondegenerately paired subspace for a left-separating bilinear pairing.
- `Papers.arxiv_2411_08830.exists_isotropic_compl_of_reflexive`: inductive construction of an
  isotropic complement for a nondegenerate reflexive bilinear form admitting hyperbolic lifts.
- `Papers.arxiv_2411_08830.exists_isotropic_graded_compl`: existence of an isotropic graded
  complement `A` with `A ⊔ I` nondegenerate and `I ≃ₗ[F] Module.Dual F A` even for `P_δ(A)^*`
  (Appendix Proposition 3.10, `proposicion 1s`).
- `Papers.arxiv_2411_08830.erratum_prop1s_char2_counterexample`: counterexample over
  `AlgebraicClosure (ZMod 2)` showing the necessity of `(2 : F) ≠ 0` when `δ = 0`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, Appendix, Proposition 3.10
  `proposicion 1s`, lines 1037–1093).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra TauCeti.LinearMap

private lemma disjoint_of_isotropic_sup_nondegenerate {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : LinearMap.BilinForm R M} {A I : Submodule R M}
    (hA : ∀ x ∈ A, ∀ y ∈ A, B x y = 0) (hI : ∀ x ∈ I, ∀ y ∈ I, B x y = 0)
    (hAI : (B.restrict (A ⊔ I)).Nondegenerate) : Disjoint A I := by
  rw [Submodule.disjoint_def]
  intro z hzA hzI
  refine Subtype.ext_iff.mp (hAI.1 ⟨z, Submodule.mem_sup_left hzA⟩ fun ⟨w, hwAI⟩ ↦ ?_)
  obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hwAI
  change B z (a + y) = 0
  rw [map_add, hA z hzA a ha, hI z hzI y hy, add_zero]

/-! ### Coordinate-free dual pairing and reflexive-form induction -/

section PairingInduction

variable {F X Y : Type*} [Field F] [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

private lemma exists_nondegenerate_pairing_submodule_aux (P : X →ₗ[F] Y →ₗ[F] F) :
    ∀ (n : ℕ) (W : Submodule F Y) (I : Submodule F X),
      Module.finrank F I = n →
      (∀ x ∈ I, (∀ y ∈ W, P x y = 0) → x = 0) →
      ∃ A ≤ W, Module.finrank F A = Module.finrank F I ∧
        ∀ x ∈ I, (∀ y ∈ A, P x y = 0) → x = 0
  | 0, W, I, hdim, _ => by
    have hI : I = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨⊥, bot_le, by rw [hI, finrank_bot, finrank_bot],
      fun x hx _ ↦ by rwa [hI, Submodule.mem_bot] at hx⟩
  | n + 1, W, I, hdim, hsep => by
    have hI_ne : I ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
    obtain ⟨x₀, hx₀I, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
    have hex_u : ∃ u ∈ W, P x₀ u ≠ 0 := by
      by_contra h
      push Not at h
      exact hx₀_ne (hsep x₀ hx₀I h)
    obtain ⟨u, huW, hxu⟩ := hex_u
    let v : Y := (P x₀ u)⁻¹ • u
    have hvW : v ∈ W := W.smul_mem _ huW
    have hxv : P x₀ v = 1 := by
      simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hxu]
    let I' : Submodule F X := I ⊓ LinearMap.ker (P.flip v)
    let W' : Submodule F Y := W ⊓ LinearMap.ker (P x₀)
    have hdisj_I : Disjoint (F ∙ x₀) I' := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      have hzv : P (c • x₀) v = 0 := by
        simpa [I', LinearMap.mem_ker, LinearMap.flip_apply] using hz2.2
      simp only [v, map_smul, LinearMap.smul_apply, smul_eq_mul] at hzv
      rw [mul_left_comm, inv_mul_cancel₀ hxu, mul_one] at hzv
      simp [hzv]
    have hsup_I : (F ∙ x₀) ⊔ I' = I := by
      refine le_antisymm
        (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀I)) inf_le_left) ?_
      intro x hxI
      have hsub : x - P x v • x₀ ∈ I' := by
        refine ⟨I.sub_mem hxI (I.smul_mem _ hx₀I), ?_⟩
        simp [LinearMap.mem_ker, LinearMap.flip_apply, hxv]
      have hdecomp : P x v • x₀ + (x - P x v • x₀) = x := add_sub_cancel _ _
      rw [← hdecomp]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨P x v, rfl⟩) hsub
    have hdim_I' : Module.finrank F I' = n := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x₀) I'
      rw [hsup_I, hdisj_I.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx₀_ne, hdim]
        at hsum
      omega
    have hsep' : ∀ x ∈ I', (∀ y ∈ W', P x y = 0) → x = 0 := by
      intro x hxI' hyW'
      refine hsep x hxI'.1 fun y hyW ↦ ?_
      have hxv0 : P x v = 0 := by
        simpa [I', LinearMap.mem_ker, LinearMap.flip_apply] using hxI'.2
      have hy' : y - P x₀ y • v ∈ W' := by
        refine ⟨W.sub_mem hyW (W.smul_mem _ hvW), ?_⟩
        simp [LinearMap.mem_ker, hxv]
      have hy_decomp : P x₀ y • v + (y - P x₀ y • v) = y := add_sub_cancel _ _
      rw [← hy_decomp, map_add, map_smul, smul_eq_mul, hxv0, mul_zero, zero_add]
      exact hyW' _ hy'
    obtain ⟨A', hA'W', hdim_A', hsep_A'⟩ :=
      exists_nondegenerate_pairing_submodule_aux P n W' I' hdim_I' hsep'
    have hdisj_A : Disjoint (F ∙ v) A' := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      have hzx : P x₀ (c • v) = 0 := by
        simpa [W', LinearMap.mem_ker] using (hA'W' hz2).2
      rw [map_smul, smul_eq_mul, hxv, mul_one] at hzx
      simp [hzx]
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hxv
    refine ⟨(F ∙ v) ⊔ A',
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        (hA'W'.trans inf_le_left), ?_, ?_⟩
    · have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) A'
      rw [hdisj_A.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv_ne, hdim_A', hdim_I']
        at hsum
      omega
    · intro x hxI hyA
      have hxv0 : P x v = 0 := hyA v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
      have hxI' : x ∈ I' := ⟨hxI, by simpa [LinearMap.mem_ker, LinearMap.flip_apply] using hxv0⟩
      exact hsep_A' x hxI' fun y hyA' ↦ hyA y (Submodule.mem_sup_right hyA')

/-- Given a bilinear pairing `P : X →ₗ[F] Y →ₗ[F] F` separating a subspace `I ≤ X` against
`W ≤ Y`, there exists a subspace `A ≤ W` with `Module.finrank F A = Module.finrank F I` such that
`P` separates `I` against `A`. -/
theorem exists_nondegenerate_pairing_submodule (P : X →ₗ[F] Y →ₗ[F] F)
    {W : Submodule F Y} {I : Submodule F X}
    (hsep : ∀ x ∈ I, (∀ y ∈ W, P x y = 0) → x = 0) :
    ∃ A ≤ W, Module.finrank F A = Module.finrank F I ∧
      ∀ x ∈ I, (∀ y ∈ A, P x y = 0) → x = 0 :=
  exists_nondegenerate_pairing_submodule_aux P (Module.finrank F I) W I rfl hsep

private noncomputable def pairingToDualEquiv (P : X →ₗ[F] Y →ₗ[F] F)
    {I : Submodule F X} {A : Submodule F Y}
    (hdim : Module.finrank F A = Module.finrank F I)
    (hsep : ∀ x ∈ I, (∀ y ∈ A, P x y = 0) → x = 0) :
    ↥I ≃ₗ[F] Module.Dual F ↥A :=
  let φ : ↥I →ₗ[F] Module.Dual F ↥A :=
    LinearMap.mk₂ F (fun x a ↦ P (x : X) (a : Y))
      (fun x₁ x₂ a ↦ by simp) (fun c x a ↦ by simp)
      (fun x a₁ a₂ ↦ by simp) (fun c x a ↦ by simp)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext
    refine hsep x.1 x.2 fun y hy ↦ ?_
    exact DFunLike.congr_fun hx ⟨y, hy⟩
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hker : Module.finrank F (LinearMap.ker φ) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [Subspace.dual_finrank_eq, hdim]
    omega
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

private lemma pairing_separating_right (P : X →ₗ[F] Y →ₗ[F] F)
    {I : Submodule F X} {A : Submodule F Y}
    (hdim : Module.finrank F A = Module.finrank F I)
    (hsep : ∀ x ∈ I, (∀ y ∈ A, P x y = 0) → x = 0) :
    ∀ y ∈ A, (∀ x ∈ I, P x y = 0) → y = 0 := by
  intro y hy hy0
  let e := pairingToDualEquiv P hdim hsep
  let b := Module.finBasis F ↥A
  have hzero : (⟨y, hy⟩ : ↥A) = 0 := by
    refine b.ext_elem fun i ↦ ?_
    obtain ⟨x, hx⟩ := e.surjective (b.coord i)
    have hval : (b.repr ⟨y, hy⟩) i = e x ⟨y, hy⟩ := DFunLike.congr_fun hx.symm ⟨y, hy⟩
    rw [map_zero, hval]
    exact hy0 x.1 x.2
  exact congrArg Subtype.val hzero

end PairingInduction

section ReflexiveInduction

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma exists_isotropic_compl_of_reflexive_aux (β : LinearMap.BilinForm F V)
    (hrefl : ∀ x y : V, β x y = 0 ↔ β y x = 0)
    (hlift : ∀ {x u : V}, β x x = 0 → β x u = 1 →
      ∃ v ∈ Submodule.span F ({x, u} : Set V), β x v = 1 ∧ β v v = 0) :
    ∀ (n : ℕ) (W I : Submodule F V),
      I ≤ W →
      (β.restrict W).Nondegenerate →
      (∀ x ∈ I, ∀ y ∈ I, β x y = 0) →
      Module.finrank F I = n →
      ∃ A ≤ W, (∀ x ∈ A, ∀ y ∈ A, β x y = 0) ∧
        Module.finrank F A = Module.finrank F I ∧
        Disjoint A I ∧
        (β.restrict (A ⊔ I)).Nondegenerate
  | 0, W, I, _, _, _, hdim => by
    have hI : I = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨⊥, bot_le, fun x hx _ _ ↦ by rw [(Submodule.mem_bot _).mp hx, map_zero,
        LinearMap.zero_apply],
      by rw [hI], disjoint_bot_left, ?_⟩
    have hbot : (⊥ : Submodule F V) ⊔ I = ⊥ := by rw [hI, bot_sup_eq]
    rw [hbot]
    exact ⟨fun ⟨x, hx⟩ _ ↦ Subtype.ext ((Submodule.mem_bot _).mp hx),
      fun ⟨y, hy⟩ _ ↦ Subtype.ext ((Submodule.mem_bot _).mp hy)⟩
  | n + 1, W, I, hIW, hWnd, hiso, hdim => by
    have hI_ne : I ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
    obtain ⟨x₀, hx₀I, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
    have hex_u : ∃ u ∈ W, β x₀ u ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := hWnd.1 ⟨x₀, hIW hx₀I⟩ fun ⟨y, hyW⟩ ↦ h y hyW
      exact hx₀_ne (congrArg Subtype.val h0)
    obtain ⟨u, huW, hxu⟩ := hex_u
    let u₁ : V := (β x₀ u)⁻¹ • u
    have hu₁W : u₁ ∈ W := W.smul_mem _ huW
    have hxu₁ : β x₀ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hxu]
    obtain ⟨v, hv_span, hxv, hvv⟩ := hlift (hiso x₀ hx₀I x₀ hx₀I) hxu₁
    have hvW : v ∈ W := by
      have hsub : Submodule.span F ({x₀, u₁} : Set V) ≤ W :=
        Submodule.span_le.mpr (Set.insert_subset (hIW hx₀I) (Set.singleton_subset_iff.mpr hu₁W))
      exact hsub hv_span
    have hvx : β v x₀ ≠ 0 := fun h ↦ by
      have h0 := (hrefl v x₀).mp h
      rw [hxv] at h0
      exact one_ne_zero h0
    let H : Submodule F V := Submodule.span F ({x₀, v} : Set V)
    have hHW : H ≤ W :=
      Submodule.span_le.mpr (Set.insert_subset (hIW hx₀I) (Set.singleton_subset_iff.mpr hvW))
    have hH_mem : ∀ z ∈ H, ∃ a b : F, a • x₀ + b • v = z := by
      intro z hz
      rw [Submodule.mem_span_pair] at hz
      exact hz
    have hH_nd : (β.restrict H).Nondegenerate := by
      have hL : (β.restrict H).SeparatingLeft := fun ⟨z, hzH⟩ hz0 ↦ Subtype.ext <| by
        obtain ⟨a, b, rfl⟩ := hH_mem z hzH
        have hx₀H : x₀ ∈ H := Submodule.subset_span (by simp)
        have hvH : v ∈ H := Submodule.subset_span (by simp)
        have h1 : β (a • x₀ + b • v) x₀ = 0 := hz0 ⟨x₀, hx₀H⟩
        have h2 : β (a • x₀ + b • v) v = 0 := hz0 ⟨v, hvH⟩
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hiso x₀ hx₀I x₀ hx₀I, hvv, hxv, mul_zero, zero_add, add_zero, mul_one] at h1 h2
        have hb : b = 0 := (mul_eq_zero.mp h1).resolve_right hvx
        have ha : a = 0 := h2
        simp [ha, hb]
      have hR : (β.restrict H).SeparatingRight := fun ⟨z, hzH⟩ hz0 ↦ Subtype.ext <| by
        refine Subtype.ext_iff.mp (hL ⟨z, hzH⟩ fun ⟨w, hwH⟩ ↦ ?_)
        exact (hrefl w z).mp (hz0 ⟨w, hwH⟩)
      exact ⟨hL, hR⟩
    let W' : Submodule F V := W ⊓ β.orthogonal H
    let I' : Submodule F V := I ⊓ β.orthogonal (F ∙ v)
    have hW'_mem : ∀ y : V, y ∈ W' ↔ y ∈ W ∧ β x₀ y = 0 ∧ β v y = 0 := by
      intro y
      refine ⟨fun ⟨hyW, hyH⟩ ↦ ⟨hyW, hyH x₀ (Submodule.subset_span (by simp)),
          hyH v (Submodule.subset_span (by simp))⟩,
        fun ⟨hyW, hyx, hyv⟩ ↦ ⟨hyW, fun z hzH ↦ ?_⟩⟩
      obtain ⟨a, b, rfl⟩ := hH_mem z hzH
      simp [hyx, hyv]
    have hI'W' : I' ≤ W' := by
      intro x hxI'
      rw [hW'_mem]
      refine ⟨hIW hxI'.1, hiso x₀ hx₀I x hxI'.1, hxI'.2 v (Submodule.mem_span_singleton_self v)⟩
    have hW'_nd : (β.restrict W').Nondegenerate := by
      have hL : (β.restrict W').SeparatingLeft := fun ⟨w, hwW'⟩ hw0 ↦ Subtype.ext <| by
        have hw_zero : (⟨w, hwW'.1⟩ : ↥W) = 0 := by
          refine hWnd.1 ⟨w, hwW'.1⟩ fun ⟨y, hyW⟩ ↦ ?_
          let h : V := ((β v x₀)⁻¹ * β v y) • x₀ + β x₀ y • v
          have hhH : h ∈ H := H.add_mem (H.smul_mem _ (Submodule.subset_span (by simp)))
            (H.smul_mem _ (Submodule.subset_span (by simp)))
          have hy' : y - h ∈ W' := by
            rw [hW'_mem]
            refine ⟨W.sub_mem hyW (hHW hhH), ?_, ?_⟩
            · simp [h, hiso x₀ hx₀I x₀ hx₀I, hxv]
            · simp only [h, map_sub, map_add, map_smul, smul_eq_mul, hvv, mul_zero, add_zero]
              rw [mul_comm ((β v) x₀)⁻¹ _, mul_assoc, inv_mul_cancel₀ hvx, mul_one, sub_self]
          have hwh : β w h = 0 := (hrefl h w).mp (hwW'.2 h hhH)
          have hwy' : β w (y - h) = 0 := hw0 ⟨y - h, hy'⟩
          have hy_decomp : h + (y - h) = y := add_sub_cancel _ _
          change β w y = 0
          rw [← hy_decomp, map_add, hwh, hwy', add_zero]
        exact (Subtype.ext_iff.mp hw_zero : w = 0)
      have hR : (β.restrict W').SeparatingRight := fun ⟨w, hwW'⟩ hw0 ↦ Subtype.ext <| by
        refine Subtype.ext_iff.mp (hL ⟨w, hwW'⟩ fun ⟨y, hyW'⟩ ↦ ?_)
        exact (hrefl y w).mp (hw0 ⟨y, hyW'⟩)
      exact ⟨hL, hR⟩
    have hdisj_I : Disjoint (F ∙ x₀) I' := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      have hzv : β v (c • x₀) = 0 := hz2.2 v (Submodule.mem_span_singleton_self v)
      simp only [map_smul, smul_eq_mul, mul_eq_zero] at hzv
      rcases hzv with rfl | h0
      · simp
      · exact absurd h0 hvx
    have hsup_I : (F ∙ x₀) ⊔ I' = I := by
      refine le_antisymm
        (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀I)) inf_le_left) ?_
      intro x hxI
      have hsub : x - β x v • x₀ ∈ I' := by
        refine ⟨I.sub_mem hxI (I.smul_mem _ hx₀I), fun z hz ↦ ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hvx0 : β v (x - β x v • x₀) = 0 := by
          have h1 : β (x - β x v • x₀) v = 0 := by simp [hxv]
          exact (hrefl _ _).mp h1
        simp [hvx0]
      have hdecomp : β x v • x₀ + (x - β x v • x₀) = x := add_sub_cancel _ _
      rw [← hdecomp]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨β x v, rfl⟩) hsub
    have hdim_I' : Module.finrank F I' = n := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x₀) I'
      rw [hsup_I, hdisj_I.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx₀_ne, hdim]
        at hsum
      omega
    have hiso_I' : ∀ x ∈ I', ∀ y ∈ I', β x y = 0 := fun x hx y hy ↦ hiso x hx.1 y hy.1
    obtain ⟨A', hA'W', hiso_A', hdim_A', _, hA'I'_nd⟩ :=
      exists_isotropic_compl_of_reflexive_aux β hrefl hlift n W' I' hI'W' hW'_nd hiso_I' hdim_I'
    have hdisj_A : Disjoint (F ∙ v) A' := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
      have hzx : β x₀ (c • v) = 0 := ((hW'_mem _).mp (hA'W' hz2)).2.1
      simp only [map_smul, smul_eq_mul, hxv, mul_one] at hzx
      simp [hzx]
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hxv
    let A : Submodule F V := (F ∙ v) ⊔ A'
    have hAW : A ≤ W :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        (hA'W'.trans inf_le_left)
    have hiso_A : ∀ x ∈ A, ∀ y ∈ A, β x y = 0 := by
      intro x hx y hy
      obtain ⟨u₁, hu₁, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u₂, hu₂, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hva₂ : β v a₂ = 0 := ((hW'_mem a₂).mp (hA'W' ha₂)).2.2
      have ha₁v : β a₁ v = 0 := (hrefl v a₁).mp (((hW'_mem a₁).mp (hA'W' ha₁)).2.2)
      simp [hvv, hva₂, ha₁v, hiso_A' a₁ ha₁ a₂ ha₂]
    have hdim_A : Module.finrank F A = Module.finrank F I := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) A'
      rw [hdisj_A.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv_ne, hdim_A', hdim_I']
        at hsum
      change Module.finrank F ↥((F ∙ v) ⊔ A') = Module.finrank F ↥I
      omega
    have hAI_eq : A ⊔ I = H ⊔ (A' ⊔ I') := by
      have hH_eq : H = (F ∙ x₀) ⊔ (F ∙ v) := by
        rw [← Submodule.span_union]
        congr 1
      rw [hH_eq, ← hsup_I]
      dsimp only [A]
      rw [sup_assoc, sup_left_comm A', ← sup_assoc, sup_comm (F ∙ v) (F ∙ x₀)]
    have hAI_nd : (β.restrict (A ⊔ I)).Nondegenerate := by
      have hL : (β.restrict (A ⊔ I)).SeparatingLeft := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
        rw [hAI_eq] at hzAI
        obtain ⟨h, hhH, u, huA'I', rfl⟩ := Submodule.mem_sup.mp hzAI
        have hu_orth : ∀ w ∈ H, β w u = 0 := by
          intro w hwH
          obtain ⟨a', ha', y', hy', rfl⟩ := Submodule.mem_sup.mp huA'I'
          rw [map_add, (hA'W' ha').2 w hwH, (hI'W' hy').2 w hwH, add_zero]
        have hh_zero : h = 0 := by
          refine Subtype.ext_iff.mp (hH_nd.1 ⟨h, hhH⟩ fun ⟨w, hwH⟩ ↦ ?_)
          have hwAI : w ∈ A ⊔ I := by
            rw [hAI_eq]
            exact Submodule.mem_sup_left hwH
          have hzw := hz0 ⟨w, hwAI⟩
          change β (h + u) w = 0 at hzw
          rw [map_add, LinearMap.add_apply, (hrefl w u).mp (hu_orth w hwH), add_zero] at hzw
          exact hzw
        have hu_zero : u = 0 := by
          refine Subtype.ext_iff.mp (hA'I'_nd.1 ⟨u, huA'I'⟩ fun ⟨w, hwA'I'⟩ ↦ ?_)
          have hwAI : w ∈ A ⊔ I := by
            rw [hAI_eq]
            exact Submodule.mem_sup_right hwA'I'
          have hzw := hz0 ⟨w, hwAI⟩
          change β (h + u) w = 0 at hzw
          rwa [hh_zero, zero_add] at hzw
        simp [hh_zero, hu_zero]
      have hR : (β.restrict (A ⊔ I)).SeparatingRight := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
        refine Subtype.ext_iff.mp (hL ⟨z, hzAI⟩ fun ⟨w, hwAI⟩ ↦ ?_)
        exact (hrefl w z).mp (hz0 ⟨w, hwAI⟩)
      exact ⟨hL, hR⟩
    have hdisj_AI : Disjoint A I :=
      disjoint_of_isotropic_sup_nondegenerate hiso_A hiso hAI_nd
    exact ⟨A, hAW, hiso_A, hdim_A, hdisj_AI, hAI_nd⟩

/-- Over a field `F`, let `β : LinearMap.BilinForm F V` be a nondegenerate reflexive bilinear form
on a finite-dimensional vector space `V` admitting hyperbolic lifts
(`β x x = 0 → β x u = 1 → ∃ v ∈ span {x, u}, β x v = 1 ∧ β v v = 0`). Then every `β`-isotropic
subspace `I` admits an equidimensional `β`-isotropic complement `A` with `Disjoint A I` and
`(β.restrict (A ⊔ I)).Nondegenerate`. -/
theorem exists_isotropic_compl_of_reflexive (β : LinearMap.BilinForm F V)
    (hnd : β.Nondegenerate) (hrefl : ∀ x y : V, β x y = 0 ↔ β y x = 0)
    (hlift : ∀ {x u : V}, β x x = 0 → β x u = 1 →
      ∃ v ∈ Submodule.span F ({x, u} : Set V), β x v = 1 ∧ β v v = 0)
    {I : Submodule F V} (hiso : ∀ x ∈ I, ∀ y ∈ I, β x y = 0) :
    ∃ A : Submodule F V, (∀ x ∈ A, ∀ y ∈ A, β x y = 0) ∧
      Module.finrank F A = Module.finrank F I ∧
      Disjoint A I ∧
      (β.restrict (A ⊔ I)).Nondegenerate := by
  have htop_nd : (β.restrict (⊤ : Submodule F V)).Nondegenerate :=
    ⟨fun ⟨x, _⟩ hx ↦ Subtype.ext (hnd.1 x fun y ↦ hx ⟨y, trivial⟩),
     fun ⟨y, _⟩ hy ↦ Subtype.ext (hnd.2 y fun x ↦ hy ⟨x, trivial⟩)⟩
  obtain ⟨A, _, hiso_A, hdim_A, hdisj_AI, hAI_nd⟩ :=
    exists_isotropic_compl_of_reflexive_aux β hrefl hlift (Module.finrank F I) ⊤ I le_top
      htop_nd hiso rfl
  exact ⟨A, hiso_A, hdim_A, hdisj_AI, hAI_nd⟩

end ReflexiveInduction

/-! ### Main Theorem: Appendix Proposition 3.10 (`proposicion 1s`) -/

section MainTheorem

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [FiniteDimensional F G]
variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢]

omit [FiniteDimensional F G] in
private lemma graded_piece_inf_sup {S : Submodule F G} (hS : IsGradedSubmodule 𝒢 S) :
    (S ⊓ 𝒢 0) ⊔ (S ⊓ 𝒢 1) = S := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  rw [← proj_zero_add_proj_one 𝒢 x]
  exact Submodule.add_mem_sup ⟨hS 0 x hx, proj_mem 𝒢 0 x⟩ ⟨hS 1 x hx, proj_mem 𝒢 1 x⟩

omit [FiniteDimensional F G] [DirectSum.Decomposition 𝒢] in
private lemma finrank_graded_piece_inf (S : Submodule F G) (p : ZMod 2) :
    Module.finrank F ↥(S ⊓ 𝒢 p) = Module.finrank F ↥(subGrading 𝒢 S p) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma exists_isotropic_graded_compl_odd {B : LinearMap.BilinForm F G}
    (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm 𝒢 B) (hhom : IsHomogeneousForm 𝒢 1 B)
    {I : Submodule F G} (hI_gr : IsGradedSubmodule 𝒢 I) (hI_iso : I ≤ B.orthogonal I) :
    ∃ A : Submodule F G,
      IsGradedSubmodule 𝒢 A ∧
      A ≤ B.orthogonal A ∧
      Module.finrank F A = Module.finrank F I ∧
      Disjoint A I ∧
      (B.restrict (A ⊔ I)).Nondegenerate := by
  let I₀ : Submodule F G := I ⊓ 𝒢 0
  let I₁ : Submodule F G := I ⊓ 𝒢 1
  have hsep01 : ∀ x ∈ I₀, (∀ y ∈ 𝒢 1, B x y = 0) → x = 0 := fun x hx hy ↦
    separating_odd_pieces 𝒢 hnd hhom hx.2 (by simpa [zero_add] using hy)
  have hsep10 : ∀ x ∈ I₁, (∀ y ∈ 𝒢 0, B x y = 0) → x = 0 := fun x hx hy ↦
    separating_odd_pieces 𝒢 hnd hhom hx.2
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hy)
  obtain ⟨A₁, hA₁_le, hdim_A₁, hsep_I₀A₁⟩ :=
    exists_nondegenerate_pairing_submodule B hsep01
  obtain ⟨A₀, hA₀_le, hdim_A₀, hsep_I₁A₀⟩ :=
    exists_nondegenerate_pairing_submodule B hsep10
  let e₁₀ : ↥I₁ ≃ₗ[F] Module.Dual F ↥A₀ :=
    pairingToDualEquiv B hdim_A₀ hsep_I₁A₀
  let η : G →ₗ[F] Module.Dual F ↥A₀ :=
    LinearMap.mk₂ F (fun z a ↦ B z (a : G))
      (fun z₁ z₂ a ↦ by simp) (fun c z a ↦ by simp)
      (fun z a₁ a₂ ↦ by simp) (fun c z a ↦ by simp)
  let ψ : G →ₗ[F] ↥I₁ := e₁₀.symm.toLinearMap.comp η
  have hψ_spec : ∀ (z : G) (a : G), a ∈ A₀ → B (ψ z : G) a = B z a := by
    intro z a ha
    have heq : e₁₀ (ψ z) = η z := e₁₀.apply_symm_apply (η z)
    exact DFunLike.congr_fun heq ⟨a, ha⟩
  let adjust : G →ₗ[F] G := LinearMap.id - I₁.subtype.comp ψ
  let A'₁ : Submodule F G := A₁.map adjust
  have hA'₁_le : A'₁ ≤ 𝒢 1 := by
    rintro _ ⟨a₁, ha₁, rfl⟩
    exact (𝒢 1).sub_mem (hA₁_le ha₁) (ψ a₁).2.2
  have hB_I₀_adj : ∀ (x : G), x ∈ I₀ → ∀ (a₁ : G), B x (adjust a₁) = B x a₁ := by
    intro x hx a₁
    have hzero : B x (ψ a₁ : G) = 0 :=
      (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp
        (hI_iso hx.1) (ψ a₁ : G) (ψ a₁).2.1
    simp [adjust, map_sub, hzero]
  have hinj_adj : Set.InjOn adjust A₁ := by
    intro a₁ ha₁ b₁ hb₁ hab
    rw [← sub_eq_zero]
    refine pairing_separating_right B hdim_A₁ hsep_I₀A₁ (a₁ - b₁) (A₁.sub_mem ha₁ hb₁)
      fun x hx ↦ ?_
    rw [← hB_I₀_adj x hx (a₁ - b₁), map_sub (f := adjust), hab, sub_self, map_zero]
  have hdim_A'₁ : Module.finrank F A'₁ = Module.finrank F I₀ := by
    let f : ↥A₁ →ₗ[F] ↥A'₁ :=
      (adjust.comp A₁.subtype).codRestrict A'₁ fun x ↦ Submodule.mem_map_of_mem x.2
    have hf_inj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (hinj_adj x.2 y.2 (congrArg Subtype.val hxy))
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, a₁, ha₁, rfl⟩
      exact ⟨⟨a₁, ha₁⟩, rfl⟩
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩), hdim_A₁]
  have hsep_I₀A'₁ : ∀ x ∈ I₀, (∀ y ∈ A'₁, B x y = 0) → x = 0 := by
    intro x hx hy
    refine hsep_I₀A₁ x hx fun a₁ ha₁ ↦ ?_
    rw [← hB_I₀_adj x hx a₁]
    exact hy (adjust a₁) ⟨a₁, ha₁, rfl⟩
  have hsep_A'₁I₀ : ∀ y ∈ A'₁, (∀ x ∈ I₀, B x y = 0) → y = 0 :=
    pairing_separating_right B hdim_A'₁ hsep_I₀A'₁
  have hsep_A₀I₁ : ∀ y ∈ A₀, (∀ x ∈ I₁, B x y = 0) → y = 0 :=
    pairing_separating_right B hdim_A₀ hsep_I₁A₀
  let A : Submodule F G := A₀ ⊔ A'₁
  have hA₀_gr : IsGradedSubmodule 𝒢 A₀ := fun p x hx ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_same 𝒢 (hA₀_le hx)]; exact hx
    · rw [proj_of_mem_ne 𝒢 (hA₀_le hx) (by decide)]; exact zero_mem _
  have hA'₁_gr : IsGradedSubmodule 𝒢 A'₁ := fun p x hx ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_ne 𝒢 (hA'₁_le hx) (by decide)]; exact zero_mem _
    · rw [proj_of_mem_same 𝒢 (hA'₁_le hx)]; exact hx
  have hA_gr : IsGradedSubmodule 𝒢 A := IsGradedSubmodule.sup hA₀_gr hA'₁_gr
  have hiso_A : A ≤ B.orthogonal A := by
    intro x hx
    rw [mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hA_gr]
    intro y hy
    obtain ⟨a₀, ha₀, a'₁, ha'₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b₀, hb₀, b'₁, hb'₁, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨u₁, hu₁, rfl⟩ := ha'₁
    obtain ⟨v₁, hv₁, rfl⟩ := hb'₁
    have h00 : B a₀ b₀ = 0 := hhom.apply_eq_zero (hA₀_le ha₀) (hA₀_le hb₀) (by decide)
    have h11 : B (adjust u₁) (adjust v₁) = 0 :=
      hhom.apply_eq_zero (hA'₁_le ⟨u₁, hu₁, rfl⟩) (hA'₁_le ⟨v₁, hv₁, rfl⟩) (by decide)
    have h10 : B (adjust u₁) b₀ = 0 := by
      simp [adjust, hψ_spec u₁ b₀ hb₀]
    have h01 : B a₀ (adjust v₁) = 0 := by
      rw [hsym.swap (hA₀_le ha₀) (hA'₁_le ⟨v₁, hv₁, rfl⟩)]
      have h10' : B (adjust v₁) a₀ = 0 := by simp [adjust, hψ_spec v₁ a₀ ha₀]
      rw [h10', smul_zero]
    simp [h00, h01, h10, h11]
  have hdisj_A : Disjoint A₀ A'₁ :=
    (disjoint_iff.mpr (Superalgebra.inf_eq_bot 𝒢)).mono hA₀_le hA'₁_le
  have hdisj_I : Disjoint I₀ I₁ :=
    (disjoint_iff.mpr (Superalgebra.inf_eq_bot 𝒢)).mono inf_le_right inf_le_right
  have hdim_A : Module.finrank F A = Module.finrank F I := by
    have hsumA := Submodule.finrank_sup_add_finrank_inf_eq A₀ A'₁
    have hsumI := Submodule.finrank_sup_add_finrank_inf_eq I₀ I₁
    rw [hdisj_A.eq_bot, finrank_bot, add_zero] at hsumA
    rw [graded_piece_inf_sup 𝒢 hI_gr, hdisj_I.eq_bot, finrank_bot, add_zero] at hsumI
    change Module.finrank F ↥(A₀ ⊔ A'₁) = Module.finrank F ↥I
    omega
  have hAI_nd : (B.restrict (A ⊔ I)).Nondegenerate := by
    have hL : (B.restrict (A ⊔ I)).SeparatingLeft := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
      have hz' : z ∈ (A₀ ⊔ A'₁) ⊔ (I₀ ⊔ I₁) := by
        rw [graded_piece_inf_sup 𝒢 hI_gr]
        exact hzAI
      obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hz'
      obtain ⟨a₀, ha₀, a'₁, ha'₁, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
      have hx_iso : ∀ u ∈ I, ∀ v ∈ I, B u v = 0 := fun u hu v hv ↦
        (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp (hI_iso hu) v hv
      have ha₀_zero : a₀ = 0 := by
        refine hsep_A₀I₁ a₀ ha₀ fun y₁ hy₁ ↦ ?_
        have hy₁_mem : y₁ ∈ A ⊔ I := Submodule.mem_sup_right hy₁.1
        have h := hz0 ⟨y₁, hy₁_mem⟩
        change B ((a₀ + a'₁) + (x₀ + x₁)) y₁ = 0 at h
        have h1 : B a'₁ y₁ = 0 := hhom.apply_eq_zero (hA'₁_le ha'₁) hy₁.2 (by decide)
        have h2 : B x₀ y₁ = 0 := hx_iso x₀ hx₀.1 y₁ hy₁.1
        have h3 : B x₁ y₁ = 0 := hx_iso x₁ hx₁.1 y₁ hy₁.1
        have hsym0 : B a₀ y₁ = 0 ↔ B y₁ a₀ = 0 := by
          constructor <;> intro h0
          · rw [hsym.swap hy₁.2 (hA₀_le ha₀), h0, smul_zero]
          · rw [hsym.swap (hA₀_le ha₀) hy₁.2, h0, smul_zero]
        rw [← hsym0]
        simpa [map_add, LinearMap.add_apply, h1, h2, h3] using h
      subst ha₀_zero
      have ha'₁_zero : a'₁ = 0 := by
        refine hsep_A'₁I₀ a'₁ ha'₁ fun y₀ hy₀ ↦ ?_
        have hy₀_mem : y₀ ∈ A ⊔ I := Submodule.mem_sup_right hy₀.1
        have h := hz0 ⟨y₀, hy₀_mem⟩
        change B ((0 + a'₁) + (x₀ + x₁)) y₀ = 0 at h
        have h2 : B x₀ y₀ = 0 := hx_iso x₀ hx₀.1 y₀ hy₀.1
        have h3 : B x₁ y₀ = 0 := hx_iso x₁ hx₁.1 y₀ hy₀.1
        have hsym1 : B a'₁ y₀ = 0 ↔ B y₀ a'₁ = 0 := by
          constructor <;> intro h0
          · rw [hsym.swap hy₀.2 (hA'₁_le ha'₁), h0, smul_zero]
          · rw [hsym.swap (hA'₁_le ha'₁) hy₀.2, h0, smul_zero]
        rw [← hsym1]
        simpa [map_add, LinearMap.add_apply, h2, h3] using h
      subst ha'₁_zero
      have hx₁_zero : x₁ = 0 := by
        refine hsep_I₁A₀ x₁ hx₁ fun b₀ hb₀ ↦ ?_
        have hb₀_mem : b₀ ∈ A ⊔ I := Submodule.mem_sup_left (Submodule.mem_sup_left hb₀)
        have h := hz0 ⟨b₀, hb₀_mem⟩
        change B ((0 + 0) + (x₀ + x₁)) b₀ = 0 at h
        have h1 : B x₀ b₀ = 0 := hhom.apply_eq_zero hx₀.2 (hA₀_le hb₀) (by decide)
        simpa [map_add, LinearMap.add_apply, h1] using h
      subst hx₁_zero
      have hx₀_zero : x₀ = 0 := by
        refine hsep_I₀A'₁ x₀ hx₀ fun b'₁ hb'₁ ↦ ?_
        have hb'₁_mem : b'₁ ∈ A ⊔ I := Submodule.mem_sup_left (Submodule.mem_sup_right hb'₁)
        have h := hz0 ⟨b'₁, hb'₁_mem⟩
        change B ((0 + 0) + (x₀ + 0)) b'₁ = 0 at h
        simpa [map_add, LinearMap.add_apply] using h
      subst hx₀_zero
      simp
    have hR : (B.restrict (A ⊔ I)).SeparatingRight := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
      refine Subtype.ext_iff.mp (hL ⟨z, hzAI⟩ fun ⟨w, hwAI⟩ ↦ ?_)
      have hAI_gr : IsGradedSubmodule 𝒢 (A ⊔ I) := IsGradedSubmodule.sup hA_gr hI_gr
      have horth : z ∈ B.orthogonal (A ⊔ I) := fun u huAI ↦ hz0 ⟨u, huAI⟩
      exact (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hAI_gr).mp horth w hwAI
    exact ⟨hL, hR⟩
  have hdisj_AI : Disjoint A I :=
    disjoint_of_isotropic_sup_nondegenerate
      (fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hA_gr).mp
        (hiso_A hx) y hy)
      (fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp
        (hI_iso hx) y hy)
      hAI_nd
  exact ⟨A, hA_gr, hiso_A, hdim_A, hdisj_AI, hAI_nd⟩

private lemma exists_isotropic_graded_compl_even (htwo : (2 : F) ≠ 0)
    {B : LinearMap.BilinForm F G}
    (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm 𝒢 B) (hhom : IsHomogeneousForm 𝒢 0 B)
    {I : Submodule F G} (hI_gr : IsGradedSubmodule 𝒢 I) (hI_iso : I ≤ B.orthogonal I) :
    ∃ A : Submodule F G,
      IsGradedSubmodule 𝒢 A ∧
      A ≤ B.orthogonal A ∧
      Module.finrank F A = Module.finrank F I ∧
      Disjoint A I ∧
      (B.restrict (A ⊔ I)).Nondegenerate := by
  have hrefl₀ : ∀ x y : ↥(𝒢 0), (B.restrict (𝒢 0)) x y = 0 ↔ (B.restrict (𝒢 0)) y x = 0 := by
    intro x y
    rw [hsym.isSymm_restrict_zero.eq x y]
  have hlift₀ : ∀ {x u : ↥(𝒢 0)}, (B.restrict (𝒢 0)) x x = 0 → (B.restrict (𝒢 0)) x u = 1 →
      ∃ v ∈ Submodule.span F ({x, u} : Set ↥(𝒢 0)),
        (B.restrict (𝒢 0)) x v = 1 ∧ (B.restrict (𝒢 0)) v v = 0 := by
    intro x u hxx hxu
    let v : ↥(𝒢 0) := u - ((B.restrict (𝒢 0)) u u / 2) • x
    refine ⟨v, Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_, ?_⟩
    · simp only [v, map_sub, map_smul, smul_eq_mul, hxu, hxx]
      ring
    · have hux : (B.restrict (𝒢 0)) u x = 1 := by
        rw [hsym.isSymm_restrict_zero.eq u x, hxu]
      simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hxu, hux, hxx, mul_one, mul_zero, sub_zero]
      field_simp [htwo]
      ring
  let I₀ : Submodule F ↥(𝒢 0) := I.comap (𝒢 0).subtype
  have hiso₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, (B.restrict (𝒢 0)) x y = 0 :=
    fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp
      (hI_iso hx) y.1 hy
  obtain ⟨A₀', hiso_A₀', hdim_A₀', _, hnd_A₀'I₀'⟩ :=
    exists_isotropic_compl_of_reflexive (B.restrict (𝒢 0))
      (separating_zero_piece_of_even 𝒢 hnd hhom (p := 0)) hrefl₀ hlift₀ hiso₀
  have hrefl₁ : ∀ x y : ↥(𝒢 1), (B.restrict (𝒢 1)) x y = 0 ↔ (B.restrict (𝒢 1)) y x = 0 := by
    intro x y
    rw [hsym.isSkewSymm_restrict_one x y, neg_eq_zero]
  have hlift₁ : ∀ {x u : ↥(𝒢 1)}, (B.restrict (𝒢 1)) x x = 0 → (B.restrict (𝒢 1)) x u = 1 →
      ∃ v ∈ Submodule.span F ({x, u} : Set ↥(𝒢 1)),
        (B.restrict (𝒢 1)) x v = 1 ∧ (B.restrict (𝒢 1)) v v = 0 := by
    intro _ u _ hxu
    refine ⟨u, Submodule.subset_span (by simp), hxu, ?_⟩
    have hskew := hsym.isSkewSymm_restrict_one u u
    have h2 : (2 : F) * (B.restrict (𝒢 1)) u u = 0 := by
      calc (2 : F) * (B.restrict (𝒢 1)) u u
          = (B.restrict (𝒢 1)) u u + (B.restrict (𝒢 1)) u u := two_mul _
        _ = 0 := add_eq_zero_iff_eq_neg.mpr hskew
    exact (mul_eq_zero.mp h2).resolve_left htwo
  let I₁ : Submodule F ↥(𝒢 1) := I.comap (𝒢 1).subtype
  have hiso₁ : ∀ x ∈ I₁, ∀ y ∈ I₁, (B.restrict (𝒢 1)) x y = 0 :=
    fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp
      (hI_iso hx) y.1 hy
  obtain ⟨A₁', hiso_A₁', hdim_A₁', _, hnd_A₁'I₁'⟩ :=
    exists_isotropic_compl_of_reflexive (B.restrict (𝒢 1))
      (separating_zero_piece_of_even 𝒢 hnd hhom (p := 1)) hrefl₁ hlift₁ hiso₁
  let A₀ : Submodule F G := A₀'.map (𝒢 0).subtype
  let A₁ : Submodule F G := A₁'.map (𝒢 1).subtype
  have hA₀_le : A₀ ≤ 𝒢 0 := Submodule.map_subtype_le _ _
  have hA₁_le : A₁ ≤ 𝒢 1 := Submodule.map_subtype_le _ _
  let A : Submodule F G := A₀ ⊔ A₁
  have hA₀_gr : IsGradedSubmodule 𝒢 A₀ := fun p x hx ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_same 𝒢 (hA₀_le hx)]; exact hx
    · rw [proj_of_mem_ne 𝒢 (hA₀_le hx) (by decide)]; exact zero_mem _
  have hA₁_gr : IsGradedSubmodule 𝒢 A₁ := fun p x hx ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_ne 𝒢 (hA₁_le hx) (by decide)]; exact zero_mem _
    · rw [proj_of_mem_same 𝒢 (hA₁_le hx)]; exact hx
  have hA_gr : IsGradedSubmodule 𝒢 A := IsGradedSubmodule.sup hA₀_gr hA₁_gr
  have hiso_A : A ≤ B.orthogonal A := by
    intro x hx
    rw [mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hA_gr]
    intro y hy
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a₀, ha₀, rfl⟩ := hu₀
    obtain ⟨a₁, ha₁, rfl⟩ := hu₁
    obtain ⟨b₀, hb₀, rfl⟩ := hv₀
    obtain ⟨b₁, hb₁, rfl⟩ := hv₁
    have h00 : B a₀ b₀ = 0 := hiso_A₀' a₀ ha₀ b₀ hb₀
    have h11 : B a₁ b₁ = 0 := hiso_A₁' a₁ ha₁ b₁ hb₁
    have h01 : B a₀ b₁ = 0 := hhom.apply_eq_zero a₀.2 b₁.2 (by decide)
    have h10 : B a₁ b₀ = 0 := hhom.apply_eq_zero a₁.2 b₀.2 (by decide)
    simp [h00, h01, h10, h11]
  have hdisj_A : Disjoint A₀ A₁ :=
    (disjoint_iff.mpr (Superalgebra.inf_eq_bot 𝒢)).mono hA₀_le hA₁_le
  have hdisj_I : Disjoint (I ⊓ 𝒢 0) (I ⊓ 𝒢 1) :=
    (disjoint_iff.mpr (Superalgebra.inf_eq_bot 𝒢)).mono inf_le_right inf_le_right
  have hdim_I₀ : Module.finrank F ↥I₀ = Module.finrank F ↥(I ⊓ 𝒢 0) :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hdim_I₁ : Module.finrank F ↥I₁ = Module.finrank F ↥(I ⊓ 𝒢 1) :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hdim_A : Module.finrank F A = Module.finrank F I := by
    have hsumA := Submodule.finrank_sup_add_finrank_inf_eq A₀ A₁
    have hsumI := Submodule.finrank_sup_add_finrank_inf_eq (I ⊓ 𝒢 0) (I ⊓ 𝒢 1)
    have h0 : Module.finrank F A₀ = Module.finrank F A₀' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (𝒢 0).injective_subtype A₀').symm
    have h1 : Module.finrank F A₁ = Module.finrank F A₁' :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (𝒢 1).injective_subtype A₁').symm
    rw [hdisj_A.eq_bot, finrank_bot, add_zero, h0, h1, hdim_A₀', hdim_A₁', hdim_I₀, hdim_I₁]
      at hsumA
    rw [graded_piece_inf_sup 𝒢 hI_gr, hdisj_I.eq_bot, finrank_bot, add_zero] at hsumI
    change Module.finrank F ↥(A₀ ⊔ A₁) = Module.finrank F ↥I
    omega
  have hAI_nd : (B.restrict (A ⊔ I)).Nondegenerate := by
    have hL : (B.restrict (A ⊔ I)).SeparatingLeft := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
      have hz' : z ∈ (A₀ ⊔ A₁) ⊔ ((I ⊓ 𝒢 0) ⊔ (I ⊓ 𝒢 1)) := by
        rw [graded_piece_inf_sup 𝒢 hI_gr]
        exact hzAI
      obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hz'
      obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u₀, hu₀, rfl⟩ := ha₀
      obtain ⟨u₁, hu₁, rfl⟩ := ha₁
      have hz₀_mem : (u₀ : G) + x₀ ∈ (A₀' ⊔ I₀).map (𝒢 0).subtype := by
        rw [Submodule.map_sup]
        exact Submodule.add_mem_sup ⟨u₀, hu₀, rfl⟩ ⟨⟨x₀, hx₀.2⟩, hx₀.1, rfl⟩
      obtain ⟨w₀, hw₀, hw₀_eq⟩ := hz₀_mem
      have hw₀_zero : w₀ = 0 := by
        refine Subtype.ext_iff.mp (hnd_A₀'I₀'.1 ⟨w₀, hw₀⟩ fun ⟨y₀, hy₀⟩ ↦ ?_)
        have hy₀_mem : (y₀ : G) ∈ A ⊔ I := by
          obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hy₀
          have hsum : (p : G) + (q : G) = (y₀ : G) := by
            simpa only [Submodule.coe_add] using congrArg Subtype.val hpq
          have hqI : (q : G) ∈ I := hq
          rw [← hsum]
          exact Submodule.add_mem_sup
            (Submodule.mem_sup_left (Submodule.mem_map_of_mem hp)) hqI
        have h := hz0 ⟨(y₀ : G), hy₀_mem⟩
        change B (((u₀ : G) + (u₁ : G)) + (x₀ + x₁)) (y₀ : G) = 0 at h
        have h10 : B (u₁ : G) (y₀ : G) = 0 := hhom.apply_eq_zero u₁.2 y₀.2 (by decide)
        have h10' : B x₁ (y₀ : G) = 0 := hhom.apply_eq_zero hx₁.2 y₀.2 (by decide)
        have hsum0 : B ((u₀ : G) + x₀) (y₀ : G) = 0 := by
          simpa [map_add, LinearMap.add_apply, h10, h10'] using h
        change B ((𝒢 0).subtype w₀) (y₀ : G) = 0
        rwa [hw₀_eq]
      have hz₀_zero : (u₀ : G) + x₀ = 0 := by
        rw [← hw₀_eq, hw₀_zero, map_zero]
      have hz₁_mem : (u₁ : G) + x₁ ∈ (A₁' ⊔ I₁).map (𝒢 1).subtype := by
        rw [Submodule.map_sup]
        exact Submodule.add_mem_sup ⟨u₁, hu₁, rfl⟩ ⟨⟨x₁, hx₁.2⟩, hx₁.1, rfl⟩
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hz₁_mem
      have hw₁_zero : w₁ = 0 := by
        refine Subtype.ext_iff.mp (hnd_A₁'I₁'.1 ⟨w₁, hw₁⟩ fun ⟨y₁, hy₁⟩ ↦ ?_)
        have hy₁_mem : (y₁ : G) ∈ A ⊔ I := by
          obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hy₁
          have hsum : (p : G) + (q : G) = (y₁ : G) := by
            simpa only [Submodule.coe_add] using congrArg Subtype.val hpq
          have hqI : (q : G) ∈ I := hq
          rw [← hsum]
          exact Submodule.add_mem_sup
            (Submodule.mem_sup_right (Submodule.mem_map_of_mem hp)) hqI
        have h := hz0 ⟨(y₁ : G), hy₁_mem⟩
        change B (((u₀ : G) + (u₁ : G)) + (x₀ + x₁)) (y₁ : G) = 0 at h
        have h01 : B (u₀ : G) (y₁ : G) = 0 := hhom.apply_eq_zero u₀.2 y₁.2 (by decide)
        have h01' : B x₀ (y₁ : G) = 0 := hhom.apply_eq_zero hx₀.2 y₁.2 (by decide)
        have hsum1 : B ((u₁ : G) + x₁) (y₁ : G) = 0 := by
          simpa [map_add, LinearMap.add_apply, h01, h01'] using h
        change B ((𝒢 1).subtype w₁) (y₁ : G) = 0
        rwa [hw₁_eq]
      have hz₁_zero : (u₁ : G) + x₁ = 0 := by
        rw [← hw₁_eq, hw₁_zero, map_zero]
      calc ((u₀ : G) + (u₁ : G)) + (x₀ + x₁)
          = ((u₀ : G) + x₀) + ((u₁ : G) + x₁) := by abel
        _ = 0 := by rw [hz₀_zero, hz₁_zero, add_zero]
    have hR : (B.restrict (A ⊔ I)).SeparatingRight := fun ⟨z, hzAI⟩ hz0 ↦ Subtype.ext <| by
      refine Subtype.ext_iff.mp (hL ⟨z, hzAI⟩ fun ⟨w, hwAI⟩ ↦ ?_)
      have hAI_gr : IsGradedSubmodule 𝒢 (A ⊔ I) := IsGradedSubmodule.sup hA_gr hI_gr
      have horth : z ∈ B.orthogonal (A ⊔ I) := fun u huAI ↦ hz0 ⟨u, huAI⟩
      exact (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hAI_gr).mp horth w hwAI
    exact ⟨hL, hR⟩
  have hdisj_AI : Disjoint A I :=
    disjoint_of_isotropic_sup_nondegenerate
      (fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hA_gr).mp
        (hiso_A hx) y hy)
      (fun x hx y hy ↦ (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp
        (hI_iso hx) y hy)
      hAI_nd
  exact ⟨A, hA_gr, hiso_A, hdim_A, hdisj_AI, hAI_nd⟩

/-- **Appendix Proposition 3.10 (`proposicion 1s`)**: Let `(G, 𝒢)` be a finite-dimensional
superspace over a field `F` with `δ = 0 → (2 : F) ≠ 0`, let `B : LinearMap.BilinForm F G` be a
nondegenerate, super-symmetric, parity-`δ` homogeneous bilinear form, and let `I : Submodule F G`
be a graded isotropic submodule (`IsGradedSubmodule 𝒢 I`, `I ≤ B.orthogonal I`). Then there
exists a graded submodule `A : Submodule F G` such that:
- **(i)** `A` is isotropic (`A ≤ B.orthogonal A`),
- **(ii)** `Module.finrank F A = Module.finrank F I`,
- **(iii)** `Disjoint A I`, and
- **(iv)** `(B.restrict (A ⊔ I)).Nondegenerate`, together with an even linear equivalence
  `e : ↥I ≃ₗ[F] Module.Dual F ↥A` (from `subGrading 𝒢 I` to
  `dualGrading (parityShift δ (subGrading 𝒢 A))`) satisfying `e x a = B x a` for all `x : ↥I`
  and `a : ↥A` (identifying `I ≃ P_δ(A)^*` via `x ↦ B^♭(x)|_A`). -/
theorem exists_isotropic_graded_compl {δ : ZMod 2} (hchar : δ = 0 → (2 : F) ≠ 0)
    {B : LinearMap.BilinForm F G}
    (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm 𝒢 B) (hhom : IsHomogeneousForm 𝒢 δ B)
    {I : Submodule F G} (hI_gr : IsGradedSubmodule 𝒢 I) (hI_iso : I ≤ B.orthogonal I) :
    ∃ A : Submodule F G,
      IsGradedSubmodule 𝒢 A ∧
      A ≤ B.orthogonal A ∧
      Module.finrank F A = Module.finrank F I ∧
      Disjoint A I ∧
      (B.restrict (A ⊔ I)).Nondegenerate ∧
      ∃ e : ↥I ≃ₗ[F] Module.Dual F ↥A,
        IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) e ∧
          ∀ (x : ↥I) (a : ↥A), e x a = B x a := by
  have hex : ∃ A : Submodule F G,
      IsGradedSubmodule 𝒢 A ∧
      A ≤ B.orthogonal A ∧
      Module.finrank F A = Module.finrank F I ∧
      Disjoint A I ∧
      (B.restrict (A ⊔ I)).Nondegenerate := by
    rcases eq_zero_or_eq_one δ with rfl | rfl
    · exact exists_isotropic_graded_compl_even 𝒢 (hchar rfl) hnd hsym hhom hI_gr hI_iso
    · exact exists_isotropic_graded_compl_odd 𝒢 hnd hsym hhom hI_gr hI_iso
  obtain ⟨A, hA_gr, hA_iso, hA_dim, hAI_disj, hAI_nd⟩ := hex
  have hsep_IA : ∀ x ∈ I, (∀ y ∈ A, B x y = 0) → x = 0 := by
    intro x hxI hxA
    refine Subtype.ext_iff.mp
      (hAI_nd.1 ⟨x, Submodule.mem_sup_right hxI⟩ fun ⟨w, hwAI⟩ ↦ ?_)
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hwAI
    change B x (a + y) = 0
    have hxy : B x y = 0 :=
      (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hsym hhom hI_gr).mp (hI_iso hxI) y hy
    rw [map_add, hxA a ha, hxy, add_zero]
  let e : ↥I ≃ₗ[F] Module.Dual F ↥A := pairingToDualEquiv B hA_dim hsep_IA
  have he_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) e := by
    intro d x
    rw [mem_dualGrading_iff, mem_subGrading_iff]
    constructor
    · intro he_d
      have hproj_zero : proj 𝒢 (d + 1) (x : G) = 0 := by
        refine hsep_IA (proj 𝒢 (d + 1) (x : G)) (hI_gr (d + 1) (x : G) x.2) fun a ha ↦ ?_
        have ha_decomp : proj 𝒢 (d + δ) a + proj 𝒢 (d + 1 + δ) a = a := by
          rcases eq_zero_or_eq_one d with rfl | rfl <;>
            rcases eq_zero_or_eq_one δ with rfl | rfl
          · simp [proj_zero_add_proj_one 𝒢 a]
          · rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
            exact proj_zero_add_proj_one 𝒢 a
          · rw [add_zero, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
            exact proj_zero_add_proj_one 𝒢 a
          · rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_add]
            exact proj_zero_add_proj_one 𝒢 a
        have h1 : B (proj 𝒢 (d + 1) (x : G)) (proj 𝒢 (d + δ) a) = 0 :=
          hhom.apply_eq_zero (proj_mem 𝒢 (d + 1) (x : G)) (proj_mem 𝒢 (d + δ) a)
            (by rcases eq_zero_or_eq_one d with rfl | rfl <;>
              rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide)
        have h2 : B (proj 𝒢 (d + 1) (x : G)) (proj 𝒢 (d + 1 + δ) a) = 0 := by
          have hx_split : proj 𝒢 (d + 1) (x : G) = (x : G) - proj 𝒢 d (x : G) := by
            apply eq_sub_of_add_eq
            rcases eq_zero_or_eq_one d with rfl | rfl
            · simp [add_comm, proj_zero_add_proj_one 𝒢 (x : G)]
            · rw [show (1 : ZMod 2) + 1 = 0 by decide]
              exact proj_zero_add_proj_one 𝒢 (x : G)
          rw [hx_split, map_sub, LinearMap.sub_apply]
          have ha_shift :
              (⟨proj 𝒢 (d + 1 + δ) a, hA_gr (d + 1 + δ) a ha⟩ : ↥A) ∈
                parityShift δ (subGrading 𝒢 A) (d + 1) := by
            rw [parityShift_apply, mem_subGrading_iff]
            exact proj_mem 𝒢 (d + 1 + δ) a
          have hxa : B (x : G) (proj 𝒢 (d + 1 + δ) a) = 0 :=
            he_d ⟨proj 𝒢 (d + 1 + δ) a, hA_gr (d + 1 + δ) a ha⟩ ha_shift
          have hpda : B (proj 𝒢 d (x : G)) (proj 𝒢 (d + 1 + δ) a) = 0 :=
            hhom.apply_eq_zero (proj_mem 𝒢 d (x : G)) (proj_mem 𝒢 (d + 1 + δ) a)
              (by rcases eq_zero_or_eq_one d with rfl | rfl <;>
                rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide)
          rw [hxa, hpda, sub_zero]
        rw [← ha_decomp, map_add, h1, h2, add_zero]
      have hx_eq : (x : G) = proj 𝒢 d (x : G) := by
        have htot := proj_zero_add_proj_one 𝒢 (x : G)
        rcases eq_zero_or_eq_one d with rfl | rfl
        · rw [zero_add] at hproj_zero
          rw [hproj_zero, add_zero] at htot
          exact htot.symm
        · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hproj_zero
          rw [hproj_zero, zero_add] at htot
          exact htot.symm
      rw [hx_eq]
      exact proj_mem 𝒢 d (x : G)
    · intro hxd a ha
      rw [parityShift_apply, mem_subGrading_iff] at ha
      change B (x : G) (a : G) = 0
      exact hhom.apply_eq_zero hxd ha
        (by rcases eq_zero_or_eq_one d with rfl | rfl <;>
          rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide)
  exact ⟨A, hA_gr, hA_iso, hA_dim, hAI_disj, hAI_nd, e, he_even, fun _ _ ↦ rfl⟩

end MainTheorem

/-! ### Characteristic-2 Counterexample for Even Forms (`δ = 0`) -/

section CharTwoCounterexample

/-- Over the algebraically closed field `F = AlgebraicClosure (ZMod 2)` of characteristic `2`,
equipping `G = F × F` with the purely even grading `𝒢 = purelyEvenGrading F (F × F)`, the
nondegenerate symmetric even bilinear form `B((a, b), (c, d)) = a * c + b * d` (`δ = 0`), and the
`1`-dimensional graded isotropic subspace `I = F ∙ (1, 1)`, there is NO isotropic subspace `A` of
dimension `1` disjoint from `I`. In particular, Appendix Proposition 3.10 (`proposicion 1s`) fails
in characteristic `2` when `δ = 0`, even over an algebraically closed field. -/
theorem erratum_prop1s_char2_counterexample :
    let F := AlgebraicClosure (ZMod 2)
    let 𝒢 := purelyEvenGrading F (F × F)
    let B : LinearMap.BilinForm F (F × F) :=
      LinearMap.mk₂ F (fun x y ↦ x.1 * y.1 + x.2 * y.2)
        (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    let I : Submodule F (F × F) := Submodule.span F {((1 : F), (1 : F))}
    IsAlgClosed F ∧
      CharP F 2 ∧
      B.Nondegenerate ∧
      IsSuperSymmForm 𝒢 B ∧
      IsHomogeneousForm 𝒢 0 B ∧
      IsGradedSubmodule 𝒢 I ∧
      I ≤ B.orthogonal I ∧
      Module.finrank F I = 1 ∧
      ¬ ∃ A : Submodule F (F × F),
        A ≤ B.orthogonal A ∧
        Module.finrank F A = Module.finrank F I ∧
        Disjoint A I := by
  intro F 𝒢 B I
  have hchar : CharP F 2 := inferInstance
  have h11 : (1 : F) + 1 = 0 := by
    have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
    simpa [one_add_one_eq_two] using h2
  have hnd : B.Nondegenerate := by
    have hL : B.SeparatingLeft := fun x hx ↦ Prod.ext
      (by simpa [B] using hx (1, 0))
      (by simpa [B] using hx (0, 1))
    have hR : B.SeparatingRight := fun y hy ↦ Prod.ext
      (by simpa [B] using hy (1, 0))
      (by simpa [B] using hy (0, 1))
    exact ⟨hL, hR⟩
  have hsym : IsSuperSymmForm 𝒢 B := by
    rw [isSuperSymmForm_iff]
    intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · simp only [B, LinearMap.mk₂_apply, koszulSign_zero_left, one_smul]
        ring
      · rw [mem_purelyEvenGrading_one_iff] at hy
        simp [hy]
    · rw [mem_purelyEvenGrading_one_iff] at hx
      simp [hx]
  have hhom : IsHomogeneousForm 𝒢 0 B := by
    rw [isHomogeneousForm_iff]
    intro i j x y hx hy hij
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd rfl hij
      · rw [mem_purelyEvenGrading_one_iff] at hy
        simp [hy]
    · rw [mem_purelyEvenGrading_one_iff] at hx
      simp [hx]
  have hI_gr : IsGradedSubmodule 𝒢 I := by
    intro p x hx
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_same 𝒢 (mem_purelyEvenGrading_zero F (F × F) x)]; exact hx
    · rw [proj_of_mem_ne 𝒢 (mem_purelyEvenGrading_zero F (F × F) x) (by decide)]
      exact zero_mem _
  have hI_iso : I ≤ B.orthogonal I := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change (b * 1) * (a * 1) + (b * 1) * (a * 1) = 0
    calc (b * 1) * (a * 1) + (b * 1) * (a * 1)
        = (b * a) * ((1 : F) + 1) := by ring
      _ = 0 := by rw [h11, mul_zero]
  have hv_ne : ((1 : F), (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hI_dim : Module.finrank F I = 1 := finrank_span_singleton hv_ne
  refine ⟨inferInstance, hchar, hnd, hsym, hhom, hI_gr, hI_iso, hI_dim, ?_⟩
  rintro ⟨A, hA_iso, hA_dim, hAI_disj⟩
  have hA_ne : A ≠ ⊥ := fun h ↦ by rw [h, finrank_bot, hI_dim] at hA_dim; omega
  obtain ⟨v, hvA, hv_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne
  have hBvv : v.1 * v.1 + v.2 * v.2 = 0 := hA_iso hvA v hvA
  have hsq : (v.1 + v.2) * (v.1 + v.2) = 0 := by
    calc (v.1 + v.2) * (v.1 + v.2)
        = (v.1 * v.1 + v.2 * v.2) + (v.1 * v.2) * ((1 : F) + 1) := by ring
      _ = 0 := by rw [hBvv, h11, mul_zero, add_zero]
  have hsum_zero : v.1 + v.2 = 0 := mul_self_eq_zero.mp hsq
  have hv_eq : v.2 = v.1 := by
    have hself : v.1 + v.1 = 0 := by
      calc v.1 + v.1 = v.1 * ((1 : F) + 1) := by ring
        _ = 0 := by rw [h11, mul_zero]
    calc v.2 = 0 + v.2 := (zero_add _).symm
      _ = (v.1 + v.1) + v.2 := by rw [hself]
      _ = v.1 + (v.1 + v.2) := by ring
      _ = v.1 := by rw [hsum_zero, add_zero]
  have hvI : v ∈ I := by
    refine Submodule.mem_span_singleton.mpr ⟨v.1, ?_⟩
    ext <;> simp [hv_eq]
  exact hv_zero (Submodule.disjoint_def.mp hAI_disj v hvA hvI)

end CharTwoCounterexample

end Papers.arxiv_2411_08830
