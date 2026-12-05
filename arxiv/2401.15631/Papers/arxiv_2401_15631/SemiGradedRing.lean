module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez,
   Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631,
   https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# Semi-Graded Rings, Semi-Graded Modules, Tail Ideals, and Ore Localizations
Formalization of semi-graded ($\mathsf{SG}$) rings, semi-graded modules, semi-graded submodules
and quotients, tail two-sided ideals $R_{\ge t}$, strict homogeneous pieces $R'_n$ and $R''_n$,
good left Ore sets, localizable semi-graded ($\mathsf{LSG}$) modules, and Ore localizations from
Section 2 and the opening of Section 3 of Andrés Chacón, María Camila Ramírez, and Armando Reyes,
*Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open DirectSum OreLocalization

/-! ### 1. Semi-graded rings and homogeneous ring homomorphisms (Definition 2.1) -/

section SemiGradedRing
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)
/-- A `ℤ`-indexed family `R_piece : ℤ → AddSubgroup R` defines a *semi-graded ring* (`\mathsf{SG}`)
structure on `R` when `1 ∈ R_0` and `R_m * R_n ⊆ ⨆ k ≤ m + n, R_k` for all `m, n : ℤ`. -/
def IsSemiGradedRing : Prop :=
  1 ∈ R_piece 0 ∧ ∀ m n : ℤ, ∀ a ∈ R_piece m, ∀ b ∈ R_piece n, a * b ∈ ⨆ k ≤ m + n, R_piece k
theorem isSemiGradedRing_def : IsSemiGradedRing R_piece ↔
    1 ∈ R_piece 0 ∧ ∀ m n : ℤ, ∀ a ∈ R_piece m, ∀ b ∈ R_piece n, a * b ∈ ⨆ k ≤ m + n, R_piece k :=
  Iff.rfl
@[simp] theorem isSemiGradedRing_iff : IsSemiGradedRing R_piece ↔
    1 ∈ R_piece 0 ∧ ∀ m n : ℤ, ∀ a ∈ R_piece m, ∀ b ∈ R_piece n, a * b ∈ ⨆ k ≤ m + n, R_piece k :=
  Iff.rfl
/-- A semi-graded ring `(R, R_piece)` is *positively semi-graded* if `R_n = ⊥` for all `n < 0`. -/
def IsPositivelySemiGraded : Prop := ∀ n : ℤ, n < 0 → R_piece n = ⊥
@[simp] theorem isPositivelySemiGraded_iff :
    IsPositivelySemiGraded R_piece ↔ ∀ n : ℤ, n < 0 → R_piece n = ⊥ := Iff.rfl
/-- A ring homomorphism `f : R →+* S` is *homogeneous* if `f (R_n) ⊆ S_n` for all `n : ℤ`. -/
def IsHomogeneousRingHom {S : Type*} [Ring S] (R_piece : ℤ → AddSubgroup R)
    (S_piece : ℤ → AddSubgroup S) (f : R →+* S) : Prop :=
  ∀ n : ℤ, ∀ r ∈ R_piece n, f r ∈ S_piece n
@[simp] theorem isHomogeneousRingHom_iff {S : Type*} [Ring S] (R_piece : ℤ → AddSubgroup R)
    (S_piece : ℤ → AddSubgroup S) (f : R →+* S) :
    IsHomogeneousRingHom R_piece S_piece f ↔ ∀ n : ℤ, ∀ r ∈ R_piece n, f r ∈ S_piece n := Iff.rfl
theorem isHomogeneousRingHom_id : IsHomogeneousRingHom R_piece R_piece (RingHom.id R) :=
  fun _ _ hr ↦ hr
variable {R_piece}
theorem IsSemiGradedRing.one_mem_zero (hR : IsSemiGradedRing R_piece) : (1 : R) ∈ R_piece 0 := hR.1
theorem IsSemiGradedRing.mul_mem_iSup_le (hR : IsSemiGradedRing R_piece) {m n : ℤ} {a b : R}
    (ha : a ∈ R_piece m) (hb : b ∈ R_piece n) : a * b ∈ ⨆ k ≤ m + n, R_piece k :=
  hR.2 m n a ha b hb
theorem IsPositivelySemiGraded.eq_bot_of_neg (hR : IsPositivelySemiGraded R_piece) {n : ℤ}
    (hn : n < 0) : R_piece n = ⊥ := hR n hn
theorem IsPositivelySemiGraded.eq_zero_of_mem_of_neg (hR : IsPositivelySemiGraded R_piece) {n : ℤ}
    (hn : n < 0) {r : R} (hr : r ∈ R_piece n) : r = 0 :=
  AddSubgroup.mem_bot.mp (hR n hn ▸ hr)
theorem IsHomogeneousRingHom.comp {S T : Type*} [Ring S] [Ring T]
    {S_piece : ℤ → AddSubgroup S} {T_piece : ℤ → AddSubgroup T} {g : S →+* T} {f : R →+* S}
    (hg : IsHomogeneousRingHom S_piece T_piece g) (hf : IsHomogeneousRingHom R_piece S_piece f) :
    IsHomogeneousRingHom R_piece T_piece (g.comp f) := fun n r hr ↦ hg n (f r) (hf n r hr)

end SemiGradedRing

/-! ### 2. Semi-graded modules, homogeneous linear maps, and semi-graded submodules -/

section SemiGradedModule
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)
variable {M : Type*} [AddCommGroup M] [Module R M] (M_piece : ℤ → AddSubgroup M)
/-- A `ℤ`-indexed family `M_piece : ℤ → AddSubgroup M` defines a *semi-graded module*
(`\mathsf{SG}` module) over `(R, R_piece)` when `R_m • M_n ⊆ ⨆ k ≤ m + n, M_k` for all `m : ℕ`
and `n : ℤ`. -/
def IsSemiGradedModule : Prop :=
  ∀ m : ℕ, ∀ n : ℤ, ∀ r ∈ R_piece m, ∀ x ∈ M_piece n, r • x ∈ ⨆ k ≤ (m : ℤ) + n, M_piece k
@[simp] theorem isSemiGradedModule_iff : IsSemiGradedModule R_piece M_piece ↔
    ∀ m : ℕ, ∀ n : ℤ, ∀ r ∈ R_piece m, ∀ x ∈ M_piece n, r • x ∈ ⨆ k ≤ (m : ℤ) + n, M_piece k :=
  Iff.rfl
variable {R_piece M_piece}
theorem IsSemiGradedModule.smul_mem_iSup_le (hM : IsSemiGradedModule R_piece M_piece) {m : ℕ}
    {n : ℤ} {r : R} (hr : r ∈ R_piece m) {x : M} (hx : x ∈ M_piece n) :
    r • x ∈ ⨆ k ≤ (m : ℤ) + n, M_piece k := hM m n r hr x hx

/-- Over a positively semi-graded ring, `R_m • M_n ⊆ ⨆ k ≤ m + n, M_k` holds for all `m : ℤ`. -/
theorem IsSemiGradedModule.smul_mem_iSup_le_of_isPositivelySemiGraded
    (hR : IsPositivelySemiGraded R_piece) (hM : IsSemiGradedModule R_piece M_piece)
    {m n : ℤ} {r : R} (hr : r ∈ R_piece m) {x : M} (hx : x ∈ M_piece n) :
    r • x ∈ ⨆ k ≤ m + n, M_piece k := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [hR.eq_zero_of_mem_of_neg hm hr, zero_smul]; exact zero_mem _
  · have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
    simpa only [hm'] using hM m.toNat n r (hm' ▸ hr) x hx
theorem IsSemiGradedRing.toIsSemiGradedModule (hR : IsSemiGradedRing R_piece) :
    IsSemiGradedModule R_piece R_piece := fun _ _ _ hr _ hx ↦ hR.mul_mem_iSup_le hr hx

section LinearMaps
variable {N : Type*} [AddCommGroup N] [Module R N]
variable (M_piece : ℤ → AddSubgroup M) (N_piece : ℤ → AddSubgroup N)
/-- An `R`-linear map `f : M →ₗ[R] N` is *homogeneous* if `f (M_n) ⊆ N_n` for all `n : ℤ`. -/
def IsHomogeneousLinearMap (f : M →ₗ[R] N) : Prop := ∀ n : ℤ, ∀ x ∈ M_piece n, f x ∈ N_piece n
@[simp] theorem isHomogeneousLinearMap_iff (f : M →ₗ[R] N) :
    IsHomogeneousLinearMap M_piece N_piece f ↔ ∀ n : ℤ, ∀ x ∈ M_piece n, f x ∈ N_piece n := Iff.rfl
theorem isHomogeneousLinearMap_id :
    IsHomogeneousLinearMap M_piece M_piece (LinearMap.id (R := R) (M := M)) := fun _ _ hx ↦ hx
theorem isHomogeneousLinearMap_zero :
    IsHomogeneousLinearMap M_piece N_piece (0 : M →ₗ[R] N) := fun _ _ _ ↦ by simp
variable {M_piece N_piece}
theorem IsHomogeneousLinearMap.comp {P : Type*} [AddCommGroup P] [Module R P]
    {P_piece : ℤ → AddSubgroup P} {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsHomogeneousLinearMap N_piece P_piece g)
    (hf : IsHomogeneousLinearMap M_piece N_piece f) :
    IsHomogeneousLinearMap M_piece P_piece (g.comp f) := fun n x hx ↦ hg n (f x) (hf n x hx)
theorem IsHomogeneousLinearMap.add {f g : M →ₗ[R] N} (hf : IsHomogeneousLinearMap M_piece N_piece f)
    (hg : IsHomogeneousLinearMap M_piece N_piece g) :
    IsHomogeneousLinearMap M_piece N_piece (f + g) := fun n x hx ↦ add_mem (hf n x hx) (hg n x hx)
theorem IsHomogeneousLinearMap.neg {f : M →ₗ[R] N} (hf : IsHomogeneousLinearMap M_piece N_piece f) :
    IsHomogeneousLinearMap M_piece N_piece (-f) := fun n x hx ↦ neg_mem (hf n x hx)
variable [DirectSum.Decomposition M_piece] [DirectSum.Decomposition N_piece]
/-- A homogeneous linear map commutes with projection onto the `n`-th homogeneous component. -/
theorem IsHomogeneousLinearMap.apply_decompose {f : M →ₗ[R] N}
    (hf : IsHomogeneousLinearMap M_piece N_piece f) (x : M) (n : ℤ) :
    f (DirectSum.decompose M_piece x n : M) = (DirectSum.decompose N_piece (f x) n : N) := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose M_piece x, map_sum]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single n (fun i _ hin ↦ DirectSum.decompose_of_mem_ne N_piece
      (hf i _ (DirectSum.decompose M_piece x i).2) hin) (fun hn ↦ by
        simp [show (DirectSum.decompose M_piece x n : M) = 0 from congrArg Subtype.val
          (DFinsupp.notMem_support_iff (f := DirectSum.decompose M_piece x).mp hn)]),
    DirectSum.decompose_of_mem_same N_piece (hf n _ (DirectSum.decompose M_piece x n).2)]
theorem IsHomogeneousLinearMap.isHomogeneous_ker {f : M →ₗ[R] N}
    (hf : IsHomogeneousLinearMap M_piece N_piece f) :
    DirectSum.SetLike.IsHomogeneous M_piece (LinearMap.ker f) := by
  intro n x hx; rw [LinearMap.mem_ker] at hx ⊢
  rw [hf.apply_decompose, hx, DirectSum.decompose_zero]; rfl
theorem IsHomogeneousLinearMap.isHomogeneous_range {f : M →ₗ[R] N}
    (hf : IsHomogeneousLinearMap M_piece N_piece f) :
    DirectSum.SetLike.IsHomogeneous N_piece (LinearMap.range f) := by
  rintro n _ ⟨x, rfl⟩; rw [← hf.apply_decompose]; exact ⟨_, rfl⟩
theorem IsHomogeneousLinearMap.isHomogeneous_map {f : M →ₗ[R] N}
    (hf : IsHomogeneousLinearMap M_piece N_piece f) {P : Submodule R M}
    (hP : DirectSum.SetLike.IsHomogeneous M_piece P) :
    DirectSum.SetLike.IsHomogeneous N_piece (P.map f) := by
  rintro n _ ⟨x, hx, rfl⟩; rw [← hf.apply_decompose]; exact ⟨_, hP n hx, rfl⟩
theorem IsHomogeneousLinearMap.isHomogeneous_comap {f : M →ₗ[R] N}
    (hf : IsHomogeneousLinearMap M_piece N_piece f) {Q : Submodule R N}
    (hQ : DirectSum.SetLike.IsHomogeneous N_piece Q) :
    DirectSum.SetLike.IsHomogeneous M_piece (Q.comap f) := by
  intro n x hx; rw [Submodule.mem_comap] at hx ⊢; rw [hf.apply_decompose]; exact hQ n hx

end LinearMaps

/-- A submodule `N` of `(M, M_piece)` is *semi-graded* (`\mathsf{SG}` submodule) if all
homogeneous components of every `x ∈ N` lie in `N`. -/
def IsSemiGradedSubmodule (M_piece : ℤ → AddSubgroup M) [DirectSum.Decomposition M_piece]
    (N : Submodule R M) : Prop := DirectSum.SetLike.IsHomogeneous M_piece N

/-- The induced `n`-th homogeneous piece `(M_n + N) / N` on the quotient module `M ⧸ N`. -/
def quotientPiece (M_piece : ℤ → AddSubgroup M) (N : Submodule R M) (n : ℤ) :
    AddSubgroup (M ⧸ N) := (M_piece n).map (Submodule.mkQ N).toAddMonoidHom
theorem isHomogeneousLinearMap_mkQ (M_piece : ℤ → AddSubgroup M) (N : Submodule R M) :
    IsHomogeneousLinearMap M_piece (quotientPiece M_piece N) (Submodule.mkQ N) :=
  fun _ _ hx ↦ AddSubgroup.mem_map_of_mem _ hx
private lemma finset_sum_of_apply {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] (s : Finset ι) (g : ∀ i, β i) (n : ι) :
    (∑ i ∈ s, DirectSum.of β i (g i)) n = if n ∈ s then g n else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, DirectSum.add_apply, ih]; by_cases hni : n = i
    · subst hni; simp [hi, DirectSum.of_eq_same]
    · simp [hni, DirectSum.of_eq_of_ne _ _ _ hni]

/-- Equivalence (1) ↔ (2) of `[LL17, Prop. 2.6]`: `N` is a semi-graded submodule of `M` iff `N`
decomposes as the internal direct sum of `M_n ∩ N`. -/
theorem isSemiGradedSubmodule_iff_isInternal (M_piece : ℤ → AddSubgroup M)
    [DirectSum.Decomposition M_piece] (N : Submodule R M) :
    IsSemiGradedSubmodule M_piece N ↔
      DirectSum.IsInternal (fun n : ℤ ↦ (M_piece n).comap N.subtype.toAddMonoidHom) := by
  classical
  let dec := DirectSum.decompose M_piece
  let N_piece : ℤ → AddSubgroup N := fun n ↦ (M_piece n).comap N.subtype.toAddMonoidHom
  let incl : (n : ℤ) → N_piece n →+ M_piece n := fun _ ↦
    { toFun := fun x ↦ ⟨(x.1 : M), x.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcoe : ∀ d : ⨁ n : ℤ, N_piece n, DirectSum.coeAddMonoidHom M_piece (DirectSum.map incl d) =
      ((DirectSum.coeAddMonoidHom N_piece d : N) : M) := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp | of _ _ => simp [incl] | add _ _ iha ihb => simp [iha, ihb]
  constructor
  · intro hN; refine ⟨fun d₁ d₂ hd ↦ ?_, fun y ↦ ?_⟩
    · have hd' : DirectSum.coeAddMonoidHom M_piece (DirectSum.map incl d₁) =
          DirectSum.coeAddMonoidHom M_piece (DirectSum.map incl d₂) := by rw [hcoe, hcoe, hd]
      ext n : 1; simpa [incl] using congrArg (fun f : ⨁ n : ℤ, M_piece n ↦ (f n : M))
        ((DirectSum.Decomposition.isInternal M_piece).injective hd')
    · refine ⟨∑ n ∈ (dec (y : M)).support,
        DirectSum.of _ n ⟨⟨(dec (y : M) n : M), hN n y.2⟩, (dec (y : M) n).2⟩, Subtype.ext ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl fun _ _ ↦ by
        rw [DirectSum.coeAddMonoidHom_of]]; exact DirectSum.sum_support_decompose M_piece (y : M)
  · intro hInt n x hx; obtain ⟨d, hd⟩ := hInt.surjective ⟨x, hx⟩
    have hd' : DirectSum.coeAddMonoidHom M_piece (DirectSum.map incl d) = x := by rw [hcoe, hd]
    have hdec : dec x = DirectSum.map incl d := by rw [← hd']; exact dec.apply_symm_apply _
    change (dec x n : M) ∈ N; rw [hdec]; exact (d n : N).2
@[no_expose, instance_reducible]
private noncomputable def decompositionOfSurjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (A_piece : ℤ → AddSubgroup A) [DirectSum.Decomposition A_piece] (f : A →+ B)
    (hf : Function.Surjective f)
    (hker : ∀ (n : ℤ) (a : A), f a = 0 → f (DirectSum.decompose A_piece a n : A) = 0) :
    DirectSum.Decomposition (fun n : ℤ ↦ (A_piece n).map f) := by
  classical
  let proj : (n : ℤ) → A_piece n →+ (A_piece n).map f := fun n ↦
    { toFun := fun a ↦ ⟨f (a : A), AddSubgroup.mem_map_of_mem _ a.2⟩
      map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
  let liftFn : A →+ ⨁ n : ℤ, (A_piece n).map f :=
    (DirectSum.map proj).comp (DirectSum.decomposeAddEquiv A_piece).toAddMonoidHom
  let decompFn : B →+ ⨁ n : ℤ, (A_piece n).map f :=
    f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf)
      ⟨liftFn, fun a ha ↦ DFinsupp.ext fun n ↦ Subtype.ext (hker n a ha)⟩
  have hcomm : ∀ d : ⨁ n : ℤ, A_piece n,
      DirectSum.coeAddMonoidHom (fun n ↦ (A_piece n).map f) (DirectSum.map proj d) =
        f (DirectSum.coeAddMonoidHom A_piece d) := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp | of _ _ => simp [proj] | add _ _ iha ihb => simp [iha, ihb]
  refine DirectSum.Decomposition.ofAddHom (ℳ := fun n : ℤ ↦ (A_piece n).map f) decompFn ?_ ?_
  · refine AddMonoidHom.ext fun b ↦ ?_; obtain ⟨a, rfl⟩ := hf b
    simp only [decompFn, AddMonoidHom.coe_comp, Function.comp_apply, liftFn,
      AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.id_apply,
      AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply]
    rw [hcomm]; exact congrArg f ((DirectSum.decompose A_piece).symm_apply_apply a)
  · refine DirectSum.addHom_ext fun n y ↦ ?_; rcases y with ⟨b, a, ha, rfl⟩
    simp only [decompFn, AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.id_apply, liftFn,
      AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply,
      DirectSum.decompose_of_mem A_piece ha, DirectSum.map_of]; rfl

/-- The canonical direct-sum decomposition of `M ⧸ N` when `N` is a semi-graded submodule. -/
@[no_expose, instance_reducible]
noncomputable def quotientDecomposition (M_piece : ℤ → AddSubgroup M)
    [DirectSum.Decomposition M_piece] {N : Submodule R M} (hN : IsSemiGradedSubmodule M_piece N) :
    DirectSum.Decomposition (quotientPiece M_piece N) :=
  decompositionOfSurjective M_piece (Submodule.mkQ N).toAddMonoidHom (Submodule.mkQ_surjective N)
    fun n _ hx ↦
      (Submodule.Quotient.mk_eq_zero N).mpr (hN n ((Submodule.Quotient.mk_eq_zero N).mp hx))

/-- Equivalence (2) ↔ (3) of `[LL17, Prop. 2.6]`: `N` is a semi-graded submodule of `M` iff
`(M_n + N) / N` forms an internal direct sum of `M ⧸ N`. -/
theorem isSemiGradedSubmodule_iff_isInternal_quotientPiece (M_piece : ℤ → AddSubgroup M)
    [DirectSum.Decomposition M_piece] (N : Submodule R M) :
    IsSemiGradedSubmodule M_piece N ↔ DirectSum.IsInternal (quotientPiece M_piece N) := by
  classical
  constructor
  · intro hN; let _ := quotientDecomposition M_piece hN
    exact DirectSum.Decomposition.isInternal (quotientPiece M_piece N)
  · intro hInt n x hx; let dec := DirectSum.decompose M_piece
    let g : (i : ℤ) → quotientPiece M_piece N i :=
      fun i ↦ ⟨Submodule.mkQ N (dec x i : M), AddSubgroup.mem_map_of_mem _ (dec x i).2⟩
    let d : ⨁ i : ℤ, quotientPiece M_piece N i := ∑ i ∈ (dec x).support, DirectSum.of _ i (g i)
    have hd : DirectSum.coeAddMonoidHom (quotientPiece M_piece N) d = 0 := by
      rw [show DirectSum.coeAddMonoidHom (quotientPiece M_piece N) d =
        Submodule.mkQ N (∑ i ∈ (dec x).support, (dec x i : M)) by simp [d, g, map_sum],
        DirectSum.sum_support_decompose M_piece x]; exact (Submodule.Quotient.mk_eq_zero N).mpr hx
    have hdn : (d n : M ⧸ N) = 0 := by simp [hInt.injective (hd.trans (map_zero _).symm)]
    rw [show d n = (∑ i ∈ (dec x).support, DirectSum.of _ i (g i)) n from rfl,
      finset_sum_of_apply] at hdn
    split_ifs at hdn with hn
    · exact (Submodule.Quotient.mk_eq_zero N).mp hdn
    · rw [show (dec x n : M) = 0 from
        congrArg Subtype.val (DFinsupp.notMem_support_iff (f := dec x).mp hn)]; exact N.zero_mem
theorem isSemiGradedModule_quotientPiece {R_piece : ℤ → AddSubgroup R}
    {M_piece : ℤ → AddSubgroup M} (hM : IsSemiGradedModule R_piece M_piece) (N : Submodule R M) :
    IsSemiGradedModule R_piece (quotientPiece M_piece N) := by
  rintro m n r hr _ ⟨x, hx, rfl⟩
  have hmap : Submodule.mkQ N (r • x) ∈
      (⨆ k ≤ (m : ℤ) + n, M_piece k).map (Submodule.mkQ N).toAddMonoidHom :=
    AddSubgroup.mem_map_of_mem _ (hM.smul_mem_iSup_le hr hx)
  simp_rw [AddSubgroup.map_iSup] at hmap; exact hmap

/-- If `z ∈ ⨆ k ≤ B, M_piece k`, every homogeneous component of degree `j > B` vanishes. -/
theorem decompose_eq_zero_of_mem_iSup_le {M_piece : ℤ → AddSubgroup M}
    [DirectSum.Decomposition M_piece] {B j : ℤ} {z : M}
    (hz : z ∈ ⨆ k ≤ B, M_piece k) (hj : B < j) :
    (DirectSum.decompose M_piece z j : M) = 0 :=
  AddSubgroup.iSup_induction (fun k : {k : ℤ // k ≤ B} ↦ M_piece k.1)
    (C := fun w ↦ (DirectSum.decompose M_piece w j : M) = 0) (by simpa [iSup_subtype] using hz)
    (fun k _ hy ↦ DirectSum.decompose_of_mem_ne M_piece hy (ne_of_lt (lt_of_le_of_lt k.2 hj)))
    (by simp) (fun _ _ iha ihb ↦ by simp [iha, ihb])
theorem IsSemiGradedSubmodule.toIsSemiGradedModule {R_piece : ℤ → AddSubgroup R}
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsSemiGradedModule R_piece M_piece) {N : Submodule R M}
    (hN : IsSemiGradedSubmodule M_piece N) :
    IsSemiGradedModule R_piece (fun n : ℤ ↦ (M_piece n).comap N.subtype.toAddMonoidHom) := by
  classical
  intro m n r hr x hx; let dec := DirectSum.decompose M_piece
  have hsmul : r • (x : M) ∈ ⨆ k ≤ (m : ℤ) + n, M_piece k := hM.smul_mem_iSup_le hr hx
  have heq : r • x = ∑ k ∈ (dec (r • (x : M))).support,
      (⟨(dec (r • (x : M)) k : M), hN k (N.smul_mem r x.2)⟩ : N) := by
    ext; push_cast; exact (DirectSum.sum_support_decompose M_piece (r • (x : M))).symm
  rw [heq]; refine sum_mem fun k hk ↦ ?_
  have hkle : k ≤ (m : ℤ) + n := by
    by_contra! hgt; exact (DFinsupp.mem_support_iff (f := dec _).mp hk)
      (Subtype.ext (decompose_eq_zero_of_mem_iSup_le hsmul hgt))
  exact AddSubgroup.mem_iSup_of_mem k (AddSubgroup.mem_iSup_of_mem hkle (dec (r • (x : M)) k).2)

end SemiGradedModule

/-! ### 3. Intersections and the semi-graded span `⟨X⟩^{SG}` (Proposition 3.1) -/

section SemiGradedSpan
variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
variable (M_piece : ℤ → AddSubgroup M) [DirectSum.Decomposition M_piece]
include R
theorem isSemiGradedSubmodule_iInf {ι : Type*} {N : ι → Submodule R M}
    (hN : ∀ i, IsSemiGradedSubmodule M_piece (N i)) : IsSemiGradedSubmodule M_piece (⨅ i, N i) := by
  intro n x hx; rw [Submodule.mem_iInf] at hx ⊢; exact fun i ↦ hN i n (hx i)
theorem isSemiGradedSubmodule_sInf {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, IsSemiGradedSubmodule M_piece N) : IsSemiGradedSubmodule M_piece (sInf S) := by
  intro n _ hx; rw [Submodule.mem_sInf] at hx ⊢; exact fun N hN ↦ hS N hN n (hx N hN)

/-- The semi-graded submodule `\langle X \rangle^{\mathsf{SG}}` generated by `X ⊆ M`. -/
def semiGradedSpan (X : Set M) : Submodule R M :=
  sInf {N : Submodule R M | IsSemiGradedSubmodule M_piece N ∧ X ⊆ N}
theorem isSemiGradedSubmodule_semiGradedSpan (X : Set M) :
    IsSemiGradedSubmodule M_piece (semiGradedSpan (R := R) M_piece X) :=
  isSemiGradedSubmodule_sInf (R := R) M_piece fun _ hN ↦ hN.1
theorem subset_semiGradedSpan (X : Set M) : X ⊆ (semiGradedSpan (R := R) M_piece X : Set M) := by
  intro _ hx; rw [SetLike.mem_coe, semiGradedSpan, Submodule.mem_sInf]; exact fun _ hN ↦ hN.2 hx
variable {M_piece}
theorem semiGradedSpan_le {X : Set M} {N : Submodule R M} (hN : IsSemiGradedSubmodule M_piece N) :
    semiGradedSpan (R := R) M_piece X ≤ N ↔ X ⊆ N :=
  ⟨fun h ↦ (subset_semiGradedSpan (R := R) M_piece X).trans h, fun hX ↦ sInf_le ⟨hN, hX⟩⟩
theorem semiGradedSpan_mono {X Y : Set M} (hXY : X ⊆ Y) :
    semiGradedSpan (R := R) M_piece X ≤ semiGradedSpan (R := R) M_piece Y :=
  (semiGradedSpan_le (isSemiGradedSubmodule_semiGradedSpan (R := R) M_piece Y)).mpr
    (hXY.trans (subset_semiGradedSpan (R := R) M_piece Y))

/-- Proposition 3.1 (`\label{PropositionstartingSG}`): a homogeneous linear map `f : M →ₗ[R] N`
preserves semi-graded spans, i.e., `f (⟨X⟩^{SG}) = ⟨f '' X⟩^{SG}`. -/
theorem map_semiGradedSpan {N : Type*} [AddCommGroup N] [Module R N]
    {N_piece : ℤ → AddSubgroup N} [DirectSum.Decomposition N_piece]
    {f : M →ₗ[R] N} (hf : IsHomogeneousLinearMap M_piece N_piece f) (X : Set M) :
    Submodule.map f (semiGradedSpan (R := R) M_piece X) =
      semiGradedSpan (R := R) N_piece (f '' X) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]; exact (semiGradedSpan_le (hf.isHomogeneous_comap
      (isSemiGradedSubmodule_semiGradedSpan (R := R) N_piece (f '' X)))).mpr
      fun x hx ↦ subset_semiGradedSpan (R := R) N_piece (f '' X) ⟨x, hx, rfl⟩
  · exact (semiGradedSpan_le (hf.isHomogeneous_map
      (isSemiGradedSubmodule_semiGradedSpan (R := R) M_piece X))).mpr
      (Set.image_mono (subset_semiGradedSpan (R := R) M_piece X))

end SemiGradedSpan

/-! ### 4. Semi-graded ideals, tail ideals `R_{≥ t}`, good Ore sets, and `LSG` modules -/

section IdealsAndOreSets
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)
/-- A two-sided ideal `J` of `(R, R_piece)` is *semi-graded* if all homogeneous components of
every element of `J` lie in `J`. -/
def IsSemiGradedIdeal [DirectSum.Decomposition R_piece] (J : TwoSidedIdeal R) : Prop :=
  DirectSum.SetLike.IsHomogeneous R_piece J
/-- The induced `n`-th homogeneous piece `(R_n + J) / J` on `J.ringCon.Quotient`. -/
def quotientRingPiece (J : TwoSidedIdeal R) (n : ℤ) : AddSubgroup J.ringCon.Quotient :=
  (R_piece n).map J.ringCon.mk'.toAddMonoidHom
theorem isHomogeneousRingHom_mk' (J : TwoSidedIdeal R) :
    IsHomogeneousRingHom R_piece (quotientRingPiece R_piece J) J.ringCon.mk' :=
  fun _ _ hr ↦ AddSubgroup.mem_map_of_mem _ hr
/-- The canonical direct-sum decomposition of `J.ringCon.Quotient` for a semi-graded two-sided
ideal `J`. -/
@[no_expose, instance_reducible]
noncomputable def quotientRingDecomposition [DirectSum.Decomposition R_piece]
    {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    DirectSum.Decomposition (quotientRingPiece R_piece J) :=
  decompositionOfSurjective R_piece J.ringCon.mk'.toAddMonoidHom J.ringCon.mk'_surjective
    fun n _ hr ↦ J.ringCon.eq.mpr (hJ n (J.ringCon.eq.mp hr))
theorem isSemiGradedRing_quotientRingPiece {R_piece : ℤ → AddSubgroup R}
    (hR : IsSemiGradedRing R_piece) (J : TwoSidedIdeal R) :
    IsSemiGradedRing (quotientRingPiece R_piece J) := by
  refine ⟨⟨1, hR.one_mem_zero, rfl⟩, ?_⟩; rintro m n _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hmap : J.ringCon.mk' (a * b) ∈
      (⨆ k ≤ m + n, R_piece k).map J.ringCon.mk'.toAddMonoidHom :=
    AddSubgroup.mem_map_of_mem _ (hR.mul_mem_iSup_le ha hb)
  simp_rw [AddSubgroup.map_iSup] at hmap; exact hmap

section TailIdeals
variable [DirectSum.Decomposition R_piece]
theorem isSemiGradedIdeal_sInf {S : Set (TwoSidedIdeal R)}
    (hS : ∀ J ∈ S, IsSemiGradedIdeal R_piece J) : IsSemiGradedIdeal R_piece (sInf S) := by
  intro n _ hr; rw [TwoSidedIdeal.mem_sInf] at hr ⊢; exact fun J hJ ↦ hS J hJ n (hr J hJ)
/-- For `t : ℕ`, the tail two-sided ideal `R_{≥ t}` is the intersection of all semi-graded
two-sided ideals of `R` containing `R_k` for every `k ≥ t`. -/
def tailTwoSidedIdeal (t : ℕ) : TwoSidedIdeal R :=
  sInf {J : TwoSidedIdeal R |
    IsSemiGradedIdeal R_piece J ∧ ∀ k : ℤ, (t : ℤ) ≤ k → (R_piece k : Set R) ⊆ J}
/-- The positive-degree tail two-sided ideal `R_+ = R_{≥ 1}`. -/
def positiveTailIdeal : TwoSidedIdeal R := tailTwoSidedIdeal R_piece 1
theorem isSemiGradedIdeal_tailTwoSidedIdeal (t : ℕ) :
    IsSemiGradedIdeal R_piece (tailTwoSidedIdeal R_piece t) :=
  isSemiGradedIdeal_sInf R_piece fun _ hJ ↦ hJ.1
theorem piece_subset_tailTwoSidedIdeal {t : ℕ} {k : ℤ} (hk : (t : ℤ) ≤ k) :
    (R_piece k : Set R) ⊆ tailTwoSidedIdeal R_piece t := by
  intro _ hr; rw [SetLike.mem_coe, tailTwoSidedIdeal, TwoSidedIdeal.mem_sInf]
  exact fun _ hJ ↦ hJ.2 k hk hr
theorem tailTwoSidedIdeal_le {t : ℕ} {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J)
    (hk : ∀ k : ℤ, (t : ℤ) ≤ k → (R_piece k : Set R) ⊆ J) :
    tailTwoSidedIdeal R_piece t ≤ J := sInf_le ⟨hJ, hk⟩
theorem tailTwoSidedIdeal_anti : Antitone (tailTwoSidedIdeal R_piece) := fun _ _ hst ↦
  sInf_le_sInf fun _ hJ ↦ ⟨hJ.1, fun k hk ↦ hJ.2 k (le_trans (Nat.cast_le.mpr hst) hk)⟩
theorem tailTwoSidedIdeal_zero_eq_top (hR : IsSemiGradedRing R_piece) :
    tailTwoSidedIdeal R_piece 0 = ⊤ :=
  TwoSidedIdeal.eq_top _ (piece_subset_tailTwoSidedIdeal R_piece (le_refl 0) hR.one_mem_zero)
end TailIdeals

/-- The additive subgroup `R'_n` of elements `r ∈ R_n` satisfying `r * R_m ⊆ R_{n + m}`. -/
def strictRightPiece (n : ℤ) : AddSubgroup R where
  carrier := {r ∈ R_piece n | ∀ m : ℤ, ∀ h ∈ R_piece m, r * h ∈ R_piece (n + m)}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1,
    fun m h hh ↦ by rw [add_mul]; exact add_mem (ha.2 m h hh) (hb.2 m h hh)⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun m h hh ↦ by rw [neg_mul]; exact neg_mem (ha.2 m h hh)⟩
/-- The additive subgroup `R''_n` of elements `r ∈ R'_n` also satisfying `R_m * r ⊆ R_{n + m}`. -/
def strictTwoSidedPiece (n : ℤ) : AddSubgroup R where
  carrier := {r ∈ strictRightPiece R_piece n | ∀ m : ℤ, ∀ h ∈ R_piece m, h * r ∈ R_piece (n + m)}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1,
    fun m h hh ↦ by rw [mul_add]; exact add_mem (ha.2 m h hh) (hb.2 m h hh)⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun m h hh ↦ by rw [mul_neg]; exact neg_mem (ha.2 m h hh)⟩
/-- The union `R' = ⋃_{n ∈ ℤ} R'_n` of right-strict homogeneous elements. -/
def strictRightSet : Set R := ⋃ n : ℤ, (strictRightPiece R_piece n : Set R)
/-- The union `R'' = ⋃_{n ∈ ℤ} R''_n` of two-sided-strict homogeneous elements. -/
def strictTwoSidedSet : Set R := ⋃ n : ℤ, (strictTwoSidedPiece R_piece n : Set R)
variable {R_piece}
theorem one_mem_strictTwoSidedPiece_zero (hR : IsSemiGradedRing R_piece) :
    (1 : R) ∈ strictTwoSidedPiece R_piece 0 :=
  ⟨⟨hR.one_mem_zero, fun _ _ hh ↦ by simpa using hh⟩, fun _ _ hh ↦ by simpa using hh⟩
theorem mul_mem_strictRightPiece {m n : ℤ} {a b : R}
    (ha : a ∈ strictRightPiece R_piece m) (hb : b ∈ strictRightPiece R_piece n) :
    a * b ∈ strictRightPiece R_piece (m + n) :=
  ⟨ha.2 n b hb.1, fun k h hh ↦ by rw [mul_assoc, add_assoc]; exact ha.2 _ _ (hb.2 k h hh)⟩
theorem mul_mem_strictTwoSidedPiece {m n : ℤ} {a b : R}
    (ha : a ∈ strictTwoSidedPiece R_piece m) (hb : b ∈ strictTwoSidedPiece R_piece n) :
    a * b ∈ strictTwoSidedPiece R_piece (m + n) :=
  ⟨mul_mem_strictRightPiece ha.1 hb.1, fun k h hh ↦ by
    have hdeg : n + (m + k) = m + n + k := by omega
    rw [← mul_assoc, ← hdeg]; exact hb.2 _ _ (ha.2 k h hh)⟩

/-- A left Ore submonoid `S` of `(R, R_piece)` is *good* (`[CR22, Def. 3.8]`) if `S ⊆ R''` and for
every `s ∈ S` and `r ∈ R'` there exist `u ∈ R'` and `v ∈ S` such that `u * s = v * r`. -/
def IsGoodLeftOreSet (R_piece : ℤ → AddSubgroup R) (S : Submonoid R)
    [OreLocalization.OreSet S] : Prop :=
  (S : Set R) ⊆ strictTwoSidedSet R_piece ∧
    (∀ s ∈ S, ∀ r ∈ strictRightSet R_piece, ∃ u ∈ strictRightSet R_piece, ∃ v ∈ S, u * s = v * r) ∧
    (OreLocalization.oreDenom (1 : R) (1 : S) : R) * 1 =
      OreLocalization.oreNum (1 : R) (1 : S) * ((1 : S) : R)

/-- A semi-graded `R`-module `(M, M_piece)` is *localizable semi-graded* (`\mathsf{LSG}`,
`[CR22, Def. 3.9]`) if `R'_n • M_m ⊆ M_{n + m}` for all `n, m : ℤ`. -/
def IsLSGModule {M : Type*} [AddCommGroup M] [Module R M]
    (R_piece : ℤ → AddSubgroup R) (M_piece : ℤ → AddSubgroup M) : Prop :=
  IsSemiGradedModule R_piece M_piece ∧
    ∀ n m : ℤ, ∀ r ∈ strictRightPiece R_piece n, ∀ x ∈ M_piece m, r • x ∈ M_piece (n + m)
theorem IsSemiGradedRing.isLSGModule_self (hR : IsSemiGradedRing R_piece) :
    IsLSGModule R_piece R_piece := ⟨hR.toIsSemiGradedModule, fun _ _ _ hr _ hx ↦ hr.2 _ _ hx⟩

end IdealsAndOreSets

/-! ### 5. Semi-graduations on Ore localizations (Remark 2.3) -/

section OreLocalizationSemiGraded
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)
variable {M : Type*} [AddCommGroup M] [Module R M] (M_piece : ℤ → AddSubgroup M)
variable (S : Submonoid R) [OreLocalization.OreSet S]
/-- The `n`-th homogeneous piece `(S⁻¹ M)_n` of `OreLocalization S M`, generated by homogeneous
fractions `x /ₒ s` with `x ∈ M_k`, `(s : R) ∈ R''_d`, and `k - d = n`. -/
def oreLocModulePiece (n : ℤ) : AddSubgroup (OreLocalization S M) :=
  AddSubgroup.closure {q : OreLocalization S M | ∃ (k d : ℤ) (x : M) (s : S),
    x ∈ M_piece k ∧ (s : R) ∈ strictTwoSidedPiece R_piece d ∧ k - d = n ∧ q = x /ₒ s}
variable {R_piece M_piece S}
private noncomputable def degS (hS : IsGoodLeftOreSet R_piece S) (s : S) : ℤ :=
  Classical.choose (Set.mem_iUnion.mp (hS.1 s.2))
private abbrev degS_mem (hS : IsGoodLeftOreSet R_piece S) (s : S) :
    (s : R) ∈ strictTwoSidedPiece R_piece (degS hS s) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hS.1 s.2))
private abbrev div_mem {k d : ℤ} {x : M} {s : S}
    (hx : x ∈ M_piece k) (hs : (s : R) ∈ strictTwoSidedPiece R_piece d) :
    x /ₒ s ∈ oreLocModulePiece R_piece M_piece S (k - d) :=
  AddSubgroup.subset_closure ⟨k, d, x, s, hx, hs, rfl, rfl⟩
private lemma oreLoc_subsingleton_of_zero_mem (h0 : (0 : R) ∈ S) :
    Subsingleton (OreLocalization S M) := ⟨fun a b ↦ by
  induction a with | _ xa sa; induction b with | _ xb sb
  exact OreLocalization.oreDiv_eq_iff.mpr ⟨⟨0, h0⟩, 0, by simp, by simp⟩⟩
private lemma oreDiv_mem_iSup_le_of_iSup_le {B N : ℤ} {z : M} {s : S} {ds : ℤ}
    (hz : z ∈ ⨆ j ≤ B, M_piece j) (hs : (s : R) ∈ strictTwoSidedPiece R_piece ds)
    (hBN : B - ds ≤ N) : z /ₒ s ∈ ⨆ j ≤ N, oreLocModulePiece R_piece M_piece S j :=
  AddSubgroup.iSup_induction (fun j : {j : ℤ // j ≤ B} ↦ M_piece j.1)
    (C := fun w ↦ w /ₒ s ∈ ⨆ j ≤ N, oreLocModulePiece R_piece M_piece S j)
    (by simpa [iSup_subtype] using hz) (fun j _ hy ↦ AddSubgroup.mem_iSup_of_mem (j.1 - ds)
      (AddSubgroup.mem_iSup_of_mem (by have := j.2; omega) (div_mem hy hs)))
    (by simp only [OreLocalization.zero_oreDiv]; exact zero_mem _)
    (fun _ _ iha ihb ↦ by rw [← OreLocalization.add_oreDiv]; exact add_mem iha ihb)
variable [DirectSum.Decomposition R_piece]
private lemma good_left_ore_common (hS : IsGoodLeftOreSet R_piece S) {d₁ d₂ : ℤ} {s₁ s₂ : S}
    (hs₁ : (s₁ : R) ∈ strictTwoSidedPiece R_piece d₁)
    (hs₂ : (s₂ : R) ∈ strictTwoSidedPiece R_piece d₂) :
    ∃ (u : R) (v : S) (m : ℤ), u ∈ strictRightPiece R_piece m ∧
      u * (s₂ : R) = (v : R) * (s₁ : R) ∧
      ((v * s₁ : S) : R) ∈ strictTwoSidedPiece R_piece (degS hS v + d₁) ∧
      (((v * s₁ : S) : R) ≠ 0 → m + d₂ = degS hS v + d₁) := by
  obtain ⟨u, hu, v, hv, huv⟩ := hS.2.1 s₂ s₂.2 (s₁ : R) (Set.mem_iUnion.mpr ⟨d₁, hs₁.1⟩)
  rcases Set.mem_iUnion.mp hu with ⟨m, hum⟩
  refine ⟨u, ⟨v, hv⟩, m, hum, huv, mul_mem_strictTwoSidedPiece (degS_mem hS ⟨v, hv⟩) hs₁, ?_⟩
  exact fun hnz ↦ DirectSum.degree_eq_of_mem_mem R_piece
    (show v * (s₁ : R) ∈ R_piece (m + d₂) by rw [← huv]; exact hum.2 d₂ _ hs₂.1.1)
    (mul_mem_strictTwoSidedPiece (degS_mem hS ⟨v, hv⟩) hs₁).1.1 hnz

/-- Every element of `(S⁻¹ M)_n` is represented by a single homogeneous fraction `x /ₒ s` with
`x ∈ M_k`, `(s : R) ∈ R''_d`, and `k - d = n`. -/
theorem mem_oreLocModulePiece_iff (hR : IsSemiGradedRing R_piece)
    (hS : IsGoodLeftOreSet R_piece S) (hM : IsLSGModule R_piece M_piece)
    {n : ℤ} {q : OreLocalization S M} :
    q ∈ oreLocModulePiece R_piece M_piece S n ↔ ∃ (k d : ℤ) (x : M) (s : S),
      x ∈ M_piece k ∧ (s : R) ∈ strictTwoSidedPiece R_piece d ∧ k - d = n ∧ q = x /ₒ s := by
  refine ⟨fun hq ↦ ?_, fun ⟨k, d, x, s, hx, hs, hkd, hq⟩ ↦ hq ▸ hkd ▸ div_mem hx hs⟩
  induction hq using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨n, 0, 0, 1, zero_mem _, one_mem_strictTwoSidedPiece_zero hR, sub_zero n,
      (OreLocalization.zero_oreDiv 1).symm⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁, x₁, s₁, hx₁, hs₁, hkd₁, rfl⟩
    rcases ih₂ with ⟨k₂, d₂, x₂, s₂, hx₂, hs₂, hkd₂, rfl⟩
    obtain ⟨u, v, m, hum, huv, hvs₁, hdeg⟩ := good_left_ore_common hS hs₁ hs₂
    by_cases hzero : ((v * s₁ : S) : R) = 0
    · have := oreLoc_subsingleton_of_zero_mem (M := M) (hzero ▸ (v * s₁).2)
      rw [Subsingleton.elim (x₁ /ₒ s₁ + x₂ /ₒ s₂) 0]; exact ⟨n, 0, 0, 1, zero_mem _,
        one_mem_strictTwoSidedPiece_zero hR, sub_zero n, (OreLocalization.zero_oreDiv 1).symm⟩
    · have hmd : m + d₂ = degS hS v + d₁ := hdeg hzero
      refine ⟨n + (degS hS v + d₁), degS hS v + d₁, (v : R) • x₁ + u • x₂, v * s₁,
        add_mem ((show degS hS v + k₁ = n + (degS hS v + d₁) by omega) ▸
          hM.2 _ _ v (degS_mem hS v).1 x₁ hx₁)
          ((show m + k₂ = n + (degS hS v + d₁) by omega) ▸ hM.2 m k₂ u hum x₂ hx₂),
        hvs₁, add_sub_cancel_right n _, ?_⟩
      rw [OreLocalization.expand' x₁ s₁ v, OreLocalization.expand x₂ s₂ u (huv ▸ (v * s₁).2),
        show (⟨u * (s₂ : R), huv ▸ (v * s₁).2⟩ : S) = v * s₁ from Subtype.ext huv,
        ← OreLocalization.add_oreDiv, Submonoid.smul_def]
  | neg _ _ ih => rcases ih with ⟨k, d, x, s, hx, hs, hkd, rfl⟩; exact ⟨k, d, -x, s, neg_mem hx,
      hs, hkd, (eq_neg_of_add_eq_zero_right
        (by rw [OreLocalization.add_oreDiv, add_neg_cancel, OreLocalization.zero_oreDiv])).symm⟩
private lemma mul_right_eq_decompose_mul {d D : ℤ} {s : R}
    (hs : s ∈ strictTwoSidedPiece R_piece d) (r' : R) (hr's : r' * s ∈ R_piece D) :
    r' * s = (DirectSum.decompose R_piece r' (D - d) : R) * s := by
  classical
  have hsum : r' * s = ∑ i ∈ (DirectSum.decompose R_piece r').support,
      (DirectSum.decompose R_piece r' i : R) * s := by
    conv_lhs => rw [← DirectSum.sum_support_decompose R_piece r', Finset.sum_mul]
  rw [hsum]; refine Finset.sum_eq_single (D - d) (fun j _ hjn ↦ ?_) fun hnot ↦ ?_
  · by_cases hj : j ∈ (DirectSum.decompose R_piece r').support
    · have hmem : (DirectSum.decompose R_piece r' j : R) * s ∈ R_piece (j + d) := by
        rw [add_comm]; exact hs.2 j _ (DirectSum.decompose R_piece r' j).2
      have hcomp : (DirectSum.decompose R_piece (r' * s) (j + d) : R) =
          (DirectSum.decompose R_piece (∑ i ∈ (DirectSum.decompose R_piece r').support,
            (DirectSum.decompose R_piece r' i : R) * s) (j + d) : R) := by rw [← hsum]
      rw [DirectSum.decompose_of_mem_ne R_piece hr's (by omega), DirectSum.decompose_sum,
        DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single j
          (fun i _ hij ↦ DirectSum.decompose_of_mem_ne R_piece
            (by { rw [add_comm]; exact hs.2 i _ (DirectSum.decompose R_piece r' i).2 })
            (fun h ↦ hij (add_right_cancel h)))
          (fun hnj ↦ absurd hj hnj)] at hcomp
      exact (DirectSum.decompose_of_mem_same R_piece hmem).symm.trans hcomp.symm
    · simp [congrArg Subtype.val
        (DFinsupp.notMem_support_iff (f := DirectSum.decompose R_piece r').mp hj)]
  · rw [show (DirectSum.decompose R_piece r' (D - d) : R) = 0 from congrArg Subtype.val
      (DFinsupp.notMem_support_iff (f := DirectSum.decompose R_piece r').mp hnot), zero_mul]
private lemma oreDiv_smul_char_homogeneous (hS : IsGoodLeftOreSet R_piece S) {k₁ d₁ d₂ : ℤ}
    {a : R} {s₁ : S} {x : M} {s₂ : S} (ha : a ∈ R_piece k₁)
    (hs₁ : (s₁ : R) ∈ strictTwoSidedPiece R_piece d₁)
    (hs₂ : (s₂ : R) ∈ strictTwoSidedPiece R_piece d₂) :
    ∃ (u : S) (r₀ : R), r₀ ∈ R_piece (degS hS u + k₁ - d₂) ∧
      (u * s₁ : R) ∈ strictTwoSidedPiece R_piece (degS hS u + d₁) ∧
      (a /ₒ s₁) • (x /ₒ s₂) = (r₀ • x) /ₒ (u * s₁) := by
  let u : S := OreLocalization.oreDenom a s₂
  have hor : (u : R) * a = OreLocalization.oreNum a s₂ * (s₂ : R) := OreLocalization.ore_eq a s₂
  exact ⟨u, _, (DirectSum.decompose R_piece _ _).2, mul_mem_strictTwoSidedPiece (degS_mem hS u) hs₁,
    OreLocalization.oreDiv_smul_char a x s₁ s₂ _ u (hor.trans (mul_right_eq_decompose_mul hs₂ _
      (hor ▸ (degS_mem hS u).1.2 k₁ a ha)))⟩

/-- Remark 2.3 (internal decomposition of `OreLocalization S M`). -/
@[no_expose, instance_reducible]
noncomputable def oreLocModuleDecomposition [DirectSum.Decomposition M_piece]
    (hR : IsSemiGradedRing R_piece) (hS : IsGoodLeftOreSet R_piece S)
    (hM : IsLSGModule R_piece M_piece) :
    DirectSum.Decomposition (oreLocModulePiece R_piece M_piece S) := by
  classical
  let P := oreLocModulePiece R_piece M_piece S
  refine DirectSum.IsInternal.chooseDecomposition (ℳ := P) ⟨fun d₁ d₂ hd ↦ ?_, fun q ↦ ?_⟩
  · suffices h0 : ∀ d : ⨁ n : ℤ, P n, DirectSum.coeAddMonoidHom P d = 0 → d = 0 from
      sub_eq_zero.mp (h0 (d₁ - d₂) (by rw [map_sub, hd, sub_self]))
    intro d hd0
    have hrep : ∀ F : Finset ℤ, ∃ (s : S) (ds : ℤ) (y : ℤ → M),
        (s : R) ∈ strictTwoSidedPiece R_piece ds ∧
        (∀ n ∈ F, y n ∈ M_piece (n + ds) ∧ (d n : OreLocalization S M) = y n /ₒ s) := by
      intro F; induction F using Finset.induction_on with
      | empty => exact ⟨1, 0, fun _ ↦ 0, one_mem_strictTwoSidedPiece_zero hR, by simp⟩
      | @insert a F ha ih =>
        rcases ih with ⟨sF, dsF, yF, hsF, hyF⟩
        rcases (mem_oreLocModulePiece_iff hR hS hM).mp (d a).2 with
          ⟨ka, da, xa, sa, hxa, hsa, hkda, hda⟩
        obtain ⟨u, v, m, hum, huv, hvs, hdeg⟩ := good_left_ore_common hS hsa hsF
        by_cases hzero : ((v * sa : S) : R) = 0
        · have := oreLoc_subsingleton_of_zero_mem (M := M) (hzero ▸ (v * sa).2)
          exact ⟨1, 0, fun _ ↦ 0, one_mem_strictTwoSidedPiece_zero hR, fun n _ ↦ ⟨zero_mem _, by
            rw [Subsingleton.elim (d n : OreLocalization S M) 0, OreLocalization.zero_oreDiv]⟩⟩
        · have hmd : m + dsF = degS hS v + da := hdeg hzero
          refine ⟨v * sa, degS hS v + da, fun n ↦ if n = a then (v : R) • xa else u • yF n,
            hvs, fun n hn ↦ ?_⟩
          rcases Finset.mem_insert.mp hn with rfl | hnF
          · simp only [ite_true]; exact ⟨(show degS hS v + ka = n + (degS hS v + da) by omega) ▸
              hM.2 _ _ v (degS_mem hS v).1 xa hxa,
              by rw [hda, OreLocalization.expand' xa sa v, Submonoid.smul_def]⟩
          · have hna : n ≠ a := fun h ↦ ha (h ▸ hnF); simp only [hna, ite_false]
            obtain ⟨hyFn, hdFn⟩ := hyF n hnF
            exact ⟨(show m + (n + dsF) = n + (degS hS v + da) by omega) ▸
              hM.2 m (n + dsF) u hum (yF n) hyFn, by
              rw [hdFn, OreLocalization.expand (yF n) sF u (huv ▸ (v * sa).2)]; congr 1
              exact Subtype.ext huv⟩
    obtain ⟨s, ds, y, hs, hy⟩ := hrep d.support
    have hsum : (0 : M) /ₒ (1 : S) = (∑ n ∈ d.support, y n) /ₒ s := by
      rw [OreLocalization.zero_oreDiv, ← hd0, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
        DFinsupp.sum, Finset.sum_congr rfl fun n hn ↦ (hy n hn).2]
      induction d.support using Finset.induction_on with
      | empty => simp [OreLocalization.zero_oreDiv]
      | insert a F ha ih => simp [Finset.sum_insert ha, ← OreLocalization.add_oreDiv, ih]
    rcases OreLocalization.oreDiv_eq_iff.mp hsum with ⟨w, _, hw0, _⟩
    have hwsum : ∑ n ∈ d.support, (w : R) • y n = 0 := by
      rw [← Finset.smul_sum]; simpa [Submonoid.smul_def] using hw0
    let y' : ℤ → M := fun k ↦ if k ∈ d.support then y k else 0
    have hy' : ∀ k : ℤ, (w : R) • y' k ∈ M_piece (degS hS w + (k + ds)) := fun k ↦ by
      dsimp only [y']; split_ifs with hk
      · exact hM.2 _ _ w (degS_mem hS w).1 (y k) (hy k hk).1
      · simp
    ext n : 1; by_cases hn : n ∈ d.support
    · have hterm : (w : R) • y n = 0 := by
        let f : ⨁ i : ℤ, M_piece i := ∑ k ∈ d.support, DirectSum.of (fun i : ℤ ↦ M_piece i)
          (degS hS w + (k + ds)) ⟨(w : R) • y' k, hy' k⟩
        have hfzero : f = 0 := (DirectSum.Decomposition.isInternal M_piece).injective
          (by simp only [f, map_sum, DirectSum.coeAddMonoidHom_of,
            show ∑ k ∈ d.support, (w : R) • y' k = 0 by
              rw [← hwsum]; exact Finset.sum_congr rfl fun k hk ↦ by simp only [y', hk, ↓reduceIte],
            map_zero])
        have hcomp : f (degS hS w + (n + ds)) = 0 := by simp [hfzero]
        rw [show f (degS hS w + (n + ds)) = (∑ k ∈ d.support, DirectSum.of (fun i : ℤ ↦ M_piece i)
          (degS hS w + (k + ds)) ⟨(w : R) • y' k, hy' k⟩) (degS hS w + (n + ds)) from rfl,
          DFinsupp.finsetSum_apply, Finset.sum_eq_single n
            (fun k _ hkn ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)) (fun hnot ↦ absurd hn hnot),
          DirectSum.of_eq_same] at hcomp
        simpa [show y' n = y n by simp only [y', hn, ↓reduceIte]] using congrArg Subtype.val hcomp
      rw [DirectSum.zero_apply]; apply Subtype.ext
      rw [ZeroMemClass.coe_zero, (hy n hn).2, OreLocalization.expand' (y n) s w]
      change (w : R) • y n /ₒ (w * s) = 0; rw [hterm, OreLocalization.zero_oreDiv]
    · simp [DFinsupp.notMem_support_iff (f := d).mp hn]
  · induction q using OreLocalization.ind with | _ x s =>
    rw [← DirectSum.sum_support_decompose M_piece x]
    induction (DirectSum.decompose M_piece x).support using Finset.induction_on with
    | empty => exact ⟨0, by simp [OreLocalization.zero_oreDiv]⟩
    | insert k F hk ih =>
      obtain ⟨a₂, ha₂⟩ := ih
      refine ⟨DirectSum.of (fun i : ℤ ↦ P i) (k - degS hS s)
        ⟨(DirectSum.decompose M_piece x k : M) /ₒ s,
          div_mem (DirectSum.decompose M_piece x k).2 (degS_mem hS s)⟩ + a₂, ?_⟩
      rw [map_add, DirectSum.coeAddMonoidHom_of, ha₂, Finset.sum_insert hk,
        ← OreLocalization.add_oreDiv]

/-- Remark 2.3 (i) (`[CR22, Prop. 3.10]`): `OreLocalization S M` is an `\mathsf{LSG}`
`R`-module. -/
theorem isLSGModule_oreLocalization (hR : IsSemiGradedRing R_piece)
    (hR_pos : IsPositivelySemiGraded R_piece) (hS : IsGoodLeftOreSet R_piece S)
    (hM : IsLSGModule R_piece M_piece) :
    IsLSGModule R_piece (oreLocModulePiece R_piece M_piece S) := by
  refine ⟨?_, ?_⟩
  · intro m n r hr q hq
    rcases (mem_oreLocModulePiece_iff hR hS hM).mp hq with ⟨k, d, x, s, hx, hs, hkd, rfl⟩
    rw [← OreLocalization.smul_one_oreDiv_one_smul]
    obtain ⟨u, r₀, hr₀, hu1, heq⟩ := oreDiv_smul_char_homogeneous (M := M) (d₁ := 0) (d₂ := d)
      (s₁ := (1 : S)) (x := x) (s₂ := s) hS hr (one_mem_strictTwoSidedPiece_zero hR) hs
    simp only [smul_eq_mul, mul_one] at heq ⊢; rw [heq]
    exact oreDiv_mem_iSup_le_of_iSup_le
      (hM.1.smul_mem_iSup_le_of_isPositivelySemiGraded hR_pos hr₀ hx)
      (by simpa only [Submonoid.coe_mul, OneMemClass.coe_one, mul_one] using hu1) (by omega)
  · intro n' n r hr q hq
    rcases (mem_oreLocModulePiece_iff hR hS hM).mp hq with ⟨k, d, x, s, hx, hs, hkd, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hS.2.1 s s.2 r (Set.mem_iUnion.mpr ⟨n', hr⟩)
    rcases Set.mem_iUnion.mp hu with ⟨m, hum⟩; let w : S := ⟨v, hv⟩
    rw [show r • (x /ₒ s) = (u • x) /ₒ w by
      rw [← OreLocalization.smul_one_oreDiv_one_smul]
      simpa using OreLocalization.oreDiv_smul_char r x 1 s u w huv.symm]
    by_cases hzero : (w : R) * r = 0
    · obtain ⟨s', hs'⟩ := OreLocalization.ore_right_cancel u 0 s (by simpa using huv.trans hzero)
      rw [show (u • x) /ₒ w = 0 by
        rw [OreLocalization.expand' (u • x) w s', Submonoid.smul_def, ← mul_smul]
        change ((s' : R) * u) • x /ₒ (s' * w) = 0
        rw [hs', mul_zero, zero_smul, OreLocalization.zero_oreDiv]]; exact zero_mem _
    · have hvr_mem : (v : R) * r ∈ R_piece (m + d) := by rw [← huv]; exact hum.2 d _ hs.1.1
      have hdeg : m + d = degS hS w + n' := DirectSum.degree_eq_of_mem_mem R_piece hvr_mem
        ((degS_mem hS w).1.2 n' r hr.1) hzero
      exact (show (m + k) - degS hS w = n' + n by omega) ▸
        div_mem (hM.2 m k u hum x hx) (degS_mem hS w)

/-- Remark 2.3 (ii) (`[CR22, Prop. 3.11]`): `OreLocalization S R` is a semi-graded ring. -/
theorem isSemiGradedRing_oreLocalization (hR : IsSemiGradedRing R_piece)
    (hS : IsGoodLeftOreSet R_piece S) : IsSemiGradedRing (oreLocModulePiece R_piece R_piece S) := by
  refine ⟨?_, ?_⟩
  · have h1 : (1 : R) /ₒ (1 : S) ∈ oreLocModulePiece R_piece R_piece S (0 - 0) :=
      div_mem hR.one_mem_zero (one_mem_strictTwoSidedPiece_zero hR)
    simpa [OreLocalization.one_def] using h1
  · intro m n q₁ hq₁ q₂ hq₂
    rcases (mem_oreLocModulePiece_iff hR hS hR.isLSGModule_self).mp hq₁ with
      ⟨k₁, d₁, a, s₁, ha, hs₁, hkd₁, rfl⟩
    rcases (mem_oreLocModulePiece_iff hR hS hR.isLSGModule_self).mp hq₂ with
      ⟨k₂, d₂, b, s₂, hb, hs₂, hkd₂, rfl⟩
    obtain ⟨u, r₀, hr₀, hus₁, heq⟩ := oreDiv_smul_char_homogeneous (M := R) hS ha hs₁ hs₂
    change (a /ₒ s₁) • (b /ₒ s₂) ∈ _; rw [heq]
    exact oreDiv_mem_iSup_le_of_iSup_le (N := m + n) (hR.mul_mem_iSup_le hr₀ hb) hus₁ (by omega)

/-- Remark 2.3 (iii) (`[CR22, Prop. 3.12]`): `OreLocalization S M` is a semi-graded
`OreLocalization S R`-module. -/
theorem isSemiGradedModule_oreLocalization (hR : IsSemiGradedRing R_piece)
    (hR_pos : IsPositivelySemiGraded R_piece) (hS : IsGoodLeftOreSet R_piece S)
    (hM : IsLSGModule R_piece M_piece) :
    IsSemiGradedModule (oreLocModulePiece R_piece R_piece S)
      (oreLocModulePiece R_piece M_piece S) := by
  intro m n q₁ hq₁ q₂ hq₂
  rcases (mem_oreLocModulePiece_iff hR hS hR.isLSGModule_self).mp hq₁ with
    ⟨k₁, d₁, a, s₁, ha, hs₁, hkd₁, rfl⟩
  rcases (mem_oreLocModulePiece_iff hR hS hM).mp hq₂ with ⟨k₂, d₂, x, s₂, hx, hs₂, hkd₂, rfl⟩
  obtain ⟨u, r₀, hr₀, hus₁, heq⟩ := oreDiv_smul_char_homogeneous (M := M) hS ha hs₁ hs₂
  rw [heq]; exact oreDiv_mem_iSup_le_of_iSup_le (N := (m : ℤ) + n)
    (hM.1.smul_mem_iSup_le_of_isPositivelySemiGraded hR_pos hr₀ hx) hus₁ (by omega)

end OreLocalizationSemiGraded

/-! ### 6. Compatible semi-graded ideals and quotient tail ideals (Section 3) -/

section CompatibleIdeals

variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)

/-- For any two-sided ideal `J`, the canonical quotient map sends `R'_n` into `(R / J)'_n`. -/
theorem map_strictRightPiece_le (J : TwoSidedIdeal R) (n : ℤ) :
    (strictRightPiece R_piece n).map J.ringCon.mk'.toAddMonoidHom ≤
      strictRightPiece (quotientRingPiece R_piece J) n := by
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨AddSubgroup.mem_map_of_mem _ hr.1, ?_⟩
  rintro m _ ⟨h, hh, rfl⟩
  change J.ringCon.mk' r * J.ringCon.mk' h ∈ quotientRingPiece R_piece J (n + m)
  rw [← map_mul]
  exact AddSubgroup.mem_map_of_mem _ (hr.2 m h hh)

variable [DirectSum.Decomposition R_piece]

/-- A semi-graded two-sided ideal `J` of `(R, R_piece)` is *compatible* if `(R / J)'_n = R'_n / J`
for every `n : ℤ` (equivalently `(R / J)' = R' / J`). -/
def IsCompatibleSGIdeal (J : TwoSidedIdeal R) : Prop :=
  IsSemiGradedIdeal R_piece J ∧
    ∀ n : ℤ, strictRightPiece (quotientRingPiece R_piece J) n =
      (strictRightPiece R_piece n).map J.ringCon.mk'.toAddMonoidHom

theorem isCompatibleSGIdeal_def (J : TwoSidedIdeal R) :
    IsCompatibleSGIdeal R_piece J =
      (IsSemiGradedIdeal R_piece J ∧
        ∀ n : ℤ, strictRightPiece (quotientRingPiece R_piece J) n =
          (strictRightPiece R_piece n).map J.ringCon.mk'.toAddMonoidHom) :=
  rfl

@[simp]
theorem isCompatibleSGIdeal_iff (J : TwoSidedIdeal R) :
    IsCompatibleSGIdeal R_piece J ↔
      IsSemiGradedIdeal R_piece J ∧
        ∀ n : ℤ, strictRightPiece (quotientRingPiece R_piece J) n =
          (strictRightPiece R_piece n).map J.ringCon.mk'.toAddMonoidHom :=
  Iff.rfl

theorem IsCompatibleSGIdeal.isSemiGradedIdeal {J : TwoSidedIdeal R}
    (hJ : IsCompatibleSGIdeal R_piece J) : IsSemiGradedIdeal R_piece J :=
  hJ.1

/-- For a compatible semi-graded ideal `J`, every element of `(R / J)'_n` lifts to `R'_n`. -/
theorem IsCompatibleSGIdeal.exists_lift_strictRightPiece {J : TwoSidedIdeal R}
    (hJ : IsCompatibleSGIdeal R_piece J) {n : ℤ} {a : J.ringCon.Quotient}
    (ha : a ∈ strictRightPiece (quotientRingPiece R_piece J) n) :
    ∃ r ∈ strictRightPiece R_piece n, J.ringCon.mk' r = a := by
  rw [hJ.2 n] at ha
  rcases ha with ⟨r, hr, rfl⟩
  exact ⟨r, hr, rfl⟩

/-- For a semi-graded two-sided ideal `J`, `(R / J)_{≥ t}` equals the image of `R_{≥ t}` in `R / J`
(`(R/J)_{≥ t} = R_{≥ t} / J`). -/
theorem image_tailTwoSidedIdeal_mk' {J : TwoSidedIdeal R}
    [DirectSum.Decomposition (quotientRingPiece R_piece J)] (t : ℕ) :
    J.ringCon.mk' '' (tailTwoSidedIdeal R_piece t : Set R) =
      (tailTwoSidedIdeal (quotientRingPiece R_piece J) t : Set J.ringCon.Quotient) := by
  have hmk : Function.Surjective J.ringCon.mk' := J.ringCon.mk'_surjective
  let fLin : R →ₗ[ℤ] J.ringCon.Quotient := J.ringCon.mk'.toAddMonoidHom.toIntLinearMap
  have hfLin : IsHomogeneousLinearMap R_piece (quotientRingPiece R_piece J) fLin :=
    fun _ _ hy ↦ AddSubgroup.mem_map_of_mem _ hy
  have hfLin_apply : ∀ x : R, fLin x = J.ringCon.mk' x := fun _ ↦ rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    let K : TwoSidedIdeal R :=
      TwoSidedIdeal.mk'
        {x : R | J.ringCon.mk' x ∈ tailTwoSidedIdeal (quotientRingPiece R_piece J) t}
        (by simp)
        (fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb)
        (fun ha ↦ by
          simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢; exact neg_mem ha)
        (fun hb ↦ by
          simp only [Set.mem_ofPred_eq, map_mul] at hb ⊢
          exact TwoSidedIdeal.mul_mem_left _ _ _ hb)
        (fun ha ↦ by
          simp only [Set.mem_ofPred_eq, map_mul] at ha ⊢
          exact TwoSidedIdeal.mul_mem_right _ _ _ ha)
    have hK_mem : ∀ x : R, x ∈ K ↔
        J.ringCon.mk' x ∈ tailTwoSidedIdeal (quotientRingPiece R_piece J) t := fun x ↦
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    have hK_sg : IsSemiGradedIdeal R_piece K := by
      intro n x hx
      rw [hK_mem, ← hfLin_apply] at hx ⊢
      rw [hfLin.apply_decompose x n]
      exact isSemiGradedIdeal_tailTwoSidedIdeal (quotientRingPiece R_piece J) t n hx
    have hK_tail : tailTwoSidedIdeal R_piece t ≤ K :=
      tailTwoSidedIdeal_le R_piece hK_sg fun k hk x hx ↦
        (hK_mem x).mpr (piece_subset_tailTwoSidedIdeal (quotientRingPiece R_piece J) hk
          (AddSubgroup.mem_map_of_mem _ (by simpa using hx)))
    exact (hK_mem r).mp (hK_tail hr)
  · let L : TwoSidedIdeal J.ringCon.Quotient :=
      TwoSidedIdeal.mk' (J.ringCon.mk' '' (tailTwoSidedIdeal R_piece t : Set R))
        ⟨0, zero_mem _, map_zero _⟩
        (fun ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦
          ⟨a + b, add_mem ha hb, by rw [map_add, hae, hbe]⟩)
        (fun ⟨a, ha, hae⟩ ↦ ⟨-a, neg_mem ha, by rw [map_neg, hae]⟩)
        (fun {c _} ⟨a, ha, hae⟩ ↦ by
          obtain ⟨r, rfl⟩ := hmk c
          exact ⟨r * a, TwoSidedIdeal.mul_mem_left _ _ _ ha, by rw [map_mul, hae]⟩)
        (fun {_ c} ⟨a, ha, hae⟩ ↦ by
          obtain ⟨r, rfl⟩ := hmk c
          exact ⟨a * r, TwoSidedIdeal.mul_mem_right _ _ _ ha, by rw [map_mul, hae]⟩)
    have hL_mem : ∀ y : J.ringCon.Quotient, y ∈ L ↔
        y ∈ J.ringCon.mk' '' (tailTwoSidedIdeal R_piece t : Set R) := fun y ↦
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
    have hL_sg : IsSemiGradedIdeal (quotientRingPiece R_piece J) L := by
      intro n y hy
      rw [hL_mem] at hy ⊢
      rcases hy with ⟨x, hx, rfl⟩
      rw [← hfLin_apply, ← hfLin.apply_decompose x n]
      exact ⟨_, isSemiGradedIdeal_tailTwoSidedIdeal R_piece t n hx, rfl⟩
    have hL_tail : tailTwoSidedIdeal (quotientRingPiece R_piece J) t ≤ L :=
      tailTwoSidedIdeal_le (quotientRingPiece R_piece J) hL_sg fun k hk y hy ↦ by
        rw [SetLike.mem_coe, hL_mem]
        rcases hy with ⟨r, hr, rfl⟩
        exact ⟨r, piece_subset_tailTwoSidedIdeal R_piece hk (by simpa using hr), rfl⟩
    intro y hy
    exact (hL_mem y).mp (hL_tail hy)

end CompatibleIdeals

end Papers.arxiv_2401_15631
