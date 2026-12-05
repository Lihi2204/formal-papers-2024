module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafail Alizade, Engin Büyükaşık,
   Yılmaz Durğun, "Co-Kasch Modules", arXiv:2409.04059, https://arxiv.org/abs/2409.04059.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_04059/README.md.
-/

public import Mathlib.Algebra.Module.Projective
public import Papers.arxiv_2409_04059.Defs

import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.Ideal.Int

/-!
# Co-Kasch Modules: Wisbauer Category $\sigma[M]$, Relative Projectivity, and Closure Properties

Formalizes the second half of Section 2 of *Co-Kasch Modules* (`arXiv:2409.04059`,
`main.tex`) under standard Lean axioms:

* The Wisbauer category $\sigma[M]$ (`InSigma`), $M$-generated modules (`IsGeneratedBy`),
  generators for $\sigma[M]$ (`IsGeneratorForSigma`), the reduction of simple modules in
  $\sigma[M]$ to subfactors of $M$ (`isSubfactor_of_inSigma`), and the $\sigma[M]$-characterizations
  of co-Kasch modules (`isCoKasch_tfae_inSigma`).
* Relative projectivity (`IsRelativeProjective`), the unconditional reverse implication from
  `IsGeneratorForSigma R M P` to `IsCoKasch R P` (`IsGeneratorForSigma.isCoKasch`), the generator
  characterizations for self-projective and projective modules
  (`IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective_self`,
  `IsCoKasch.iff_isGeneratorForSigma_of_projective`) and for $M$-projective modules in $\sigma[M]$
  whose ambient category $\sigma[M]$ has the same simple modules as $\sigma[P]$
  (`IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective`), together with a genuine-carrier
  counterexample to the unguarded forward implication of Proposition 2.6
  (`exists_counterexample_prop_2_6`).
* Closure of co-Kasch modules under arbitrary direct sums (`IsCoKasch.dfinsupp`,
  `IsCoKasch.directSum`, `IsCoKasch.prod`), non-closure under direct summands and quotients
  witnessed on $\mathbb{Z} \times \mathbb{Q}$ (`isCoKasch_int_prod_rat`, `not_isCoKasch_rat`), and
  closure under quotients by submodules contained in the Jacobson radical
  (`IsCoKasch.quotient_of_le_jacobson`).

## Main declarations

* `Papers.arxiv_2409_04059.InSigma`, `Papers.arxiv_2409_04059.IsGeneratedBy`
* `Papers.arxiv_2409_04059.IsGeneratorForSigma`
* `Papers.arxiv_2409_04059.isSubfactor_of_inSigma`
* `Papers.arxiv_2409_04059.isCoKasch_tfae_inSigma`
* `Papers.arxiv_2409_04059.IsRelativeProjective`
* `Papers.arxiv_2409_04059.IsGeneratorForSigma.isCoKasch`
* `Papers.arxiv_2409_04059.IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective_self`
* `Papers.arxiv_2409_04059.IsCoKasch.iff_isGeneratorForSigma_of_projective`
* `Papers.arxiv_2409_04059.IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective`
* `Papers.arxiv_2409_04059.exists_counterexample_prop_2_6`
* `Papers.arxiv_2409_04059.IsCoKasch.dfinsupp`, `Papers.arxiv_2409_04059.IsCoKasch.directSum`
* `Papers.arxiv_2409_04059.isCoKasch_int_prod_rat`, `Papers.arxiv_2409_04059.not_isCoKasch_rat`
* `Papers.arxiv_2409_04059.IsCoKasch.quotient_of_le_jacobson`

## Source correspondence

* Lemma 2.4 (`main.tex:282-283`): `isSubfactor_of_inSigma`.
* Proposition 2.5 (`main.tex:290-297`): `isCoKasch_tfae_inSigma`.
* Proposition 2.6 (`main.tex:309-310`, repaired):
  `IsRelativeProjective`, `IsGeneratorForSigma`, `IsGeneratorForSigma.isCoKasch`,
  `IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective_self`,
  `IsCoKasch.iff_isGeneratorForSigma_of_projective`,
  `IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective`.
* Proposition 2.7 (`main.tex:318-319`):
  `IsCoKasch.dfinsupp`, `IsCoKasch.directSum`, `IsCoKasch.prod`.
* Unnumbered example (`main.tex:326`): `isCoKasch_int_prod_rat`, `not_isCoKasch_rat`.
* Proposition 2.8 (`main.tex:328-329`): `IsCoKasch.quotient_of_le_jacobson`.

## Formalization Notes

* Proposition 2.6 (`main.tex:309-310`) states that an $M$-projective module $P$ is co-Kasch iff $P$
  is a generator for $\sigma[M]$, combining Wisbauer 18.5 (which tests $\mathrm{Hom}_R(P, S) \neq 0$
  on simple modules $S \in \sigma[M]$) with Proposition 2.5 (which tests simple modules
  $S \in \sigma[P]$); cf. the Abstract (`main.tex:147`) and Introduction (`main.tex:182`), which
  state the projective case for $\sigma[P]$. While the reverse implication (`P` is a generator for
  $\sigma[M] \implies P$ is co-Kasch) and the $M = P$ case hold unconditionally, the forward
  implication fails when $\sigma[M]$ has simple objects outside $\sigma[P]$: see
  `exists_counterexample_prop_2_6` ($R = \mathbb{Q} \times \mathbb{Q}$, $M = R$,
  $P = \mathbb{Q} \times \{0\} \in \sigma[M]$) and `README.md#formalization-notes`.
-/

public section

universe u v w t

namespace Papers.arxiv_2409_04059

section SigmaM

variable (R : Type u) [Ring R] (M : Type v) (N : Type w)
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The Wisbauer category $\sigma[M]$: `N` belongs to $\sigma[M]$ if `N` embeds into a quotient of
a direct sum `I →₀ M`. -/
def InSigma : Prop :=
  ∃ (I : Type w) (K : Submodule R (I →₀ M)) (f : N →ₗ[R] ((I →₀ M) ⧸ K)), Function.Injective f

/-- A module `N` is **$M$-generated** if it is a homomorphic image of a direct sum `I →₀ M`. -/
def IsGeneratedBy : Prop :=
  ∃ (I : Type w) (f : (I →₀ M) →ₗ[R] N), Function.Surjective f

variable {R M N}

theorem inSigma_def :
    InSigma R M N ↔ ∃ (I : Type w) (K : Submodule R (I →₀ M)) (f : N →ₗ[R] ((I →₀ M) ⧸ K)),
      Function.Injective f :=
  by rfl

theorem isGeneratedBy_def :
    IsGeneratedBy R M N ↔ ∃ (I : Type w) (f : (I →₀ M) →ₗ[R] N), Function.Surjective f :=
  by rfl

/-- `N` is `M`-generated iff the images of all linear maps `M →ₗ[R] N` span `N`. -/
theorem isGeneratedBy_iff_iSup_range_eq_top :
    IsGeneratedBy R M N ↔ ⨆ f : M →ₗ[R] N, LinearMap.range f = ⊤ := by
  classical
  constructor
  · rintro ⟨I, f, hf⟩
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    rw [← x.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (f ∘ₗ Finsupp.lsingle i)
      ⟨x i, by simp [Finsupp.lsingle_apply]⟩
  · intro htop
    have hgen (y : N) : ∃ (k : ℕ) (g : Fin k → M →ₗ[R] N) (m : Fin k → M),
        ∑ i, g i (m i) = y := by
      have hy : y ∈ ⨆ f : M →ₗ[R] N, LinearMap.range f := htop ▸ Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun z ↦
        ∃ (k : ℕ) (g : Fin k → M →ₗ[R] N) (m : Fin k → M), ∑ i, g i (m i) = z) hy ?_ ?_ ?_
      · rintro f _ ⟨m, rfl⟩
        exact ⟨1, fun _ ↦ f, fun _ ↦ m, by simp⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      · rintro _ _ ⟨k₁, g₁, m₁, rfl⟩ ⟨k₂, g₂, m₂, rfl⟩
        exact ⟨k₁ + k₂, Fin.append g₁ g₂, Fin.append m₁ m₂, by simp [Fin.sum_univ_add]⟩
    choose k g m hsum using hgen
    let I : Type w := Σ y : N, Fin (k y)
    let F : (I →₀ M) →ₗ[R] N :=
      { toFun := fun x ↦ x.sum fun p v ↦ g p.1 p.2 v
        map_add' := fun x y ↦ Finsupp.sum_add_index (fun _ _ ↦ map_zero _)
          (fun _ _ _ _ ↦ map_add _ _ _)
        map_smul' := fun r x ↦ by
          change (r • x).sum (fun p v ↦ g p.1 p.2 v) = r • x.sum (fun p v ↦ g p.1 p.2 v)
          induction x using Finsupp.induction with
          | zero => simp
          | single_add p v x _ _ ih =>
            have hrp : r • (Finsupp.single p v + x) = Finsupp.single p (r • v) + r • x := by
              rw [smul_add, Finsupp.smul_single]
            rw [hrp, Finsupp.sum_add_index (fun _ _ ↦ map_zero _) (fun _ _ _ _ ↦ map_add _ _ _),
              Finsupp.sum_add_index (fun _ _ ↦ map_zero _) (fun _ _ _ _ ↦ map_add _ _ _)]
            simp only [Finsupp.sum_single_index, map_zero, map_smul, ih, smul_add] }
    refine ⟨I, F, fun y ↦ ⟨∑ j : Fin (k y), Finsupp.single ⟨y, j⟩ (m y j), ?_⟩⟩
    rw [map_sum]
    simpa [F] using hsum y

/-- `IsGeneratedBy R M N` holds from a surjection `(I →₀ M) →ₗ[R] N` for an index type `I` in
any universe `t`. -/
theorem IsGeneratedBy.of_surjective_finsupp {I : Type t} (f : (I →₀ M) →ₗ[R] N)
    (hf : Function.Surjective f) : IsGeneratedBy R M N := by
  refine isGeneratedBy_iff_iSup_range_eq_top.mpr (eq_top_iff.mpr fun y _ ↦ ?_)
  obtain ⟨x, rfl⟩ := hf y
  rw [← x.sum_single, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem (f ∘ₗ Finsupp.lsingle i) ⟨x i, by simp⟩

/-- If `N` embeds into a quotient of `I →₀ M` for an index type `I` in any universe `t`, then
`InSigma R M N`. -/
theorem InSigma.of_finsupp_quotient {I : Type t} {K : Submodule R (I →₀ M)}
    (f : N →ₗ[R] ((I →₀ M) ⧸ K)) (hf : Function.Injective f) : InSigma R M N := by
  classical
  choose lift hlift using fun n : N ↦ K.mkQ_surjective (f n)
  let eFin (n : N) : Fin (lift n).support.card ≃ {i : I // i ∈ (lift n).support} :=
    (lift n).support.equivFin.symm
  let J : Type w := Σ n : N, Fin (lift n).support.card
  let π : J → I := fun p ↦ (eFin p.1 p.2).1
  let L : (J →₀ M) →ₗ[R] (I →₀ M) := Finsupp.lmapDomain M R π
  let K' : Submodule R (J →₀ M) := K.comap L
  let q : ((J →₀ M) ⧸ K') →ₗ[R] ((I →₀ M) ⧸ K) := Submodule.mapQ K' K L le_rfl
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := K'.mkQ_surjective z
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero K').mpr
      ((Submodule.Quotient.mk_eq_zero K).mp hz))
  have hmem (n : N) : f n ∈ LinearMap.range q := by
    let xJ : J →₀ M := ∑ j : Fin (lift n).support.card,
      Finsupp.single ⟨n, j⟩ (lift n (eFin n j).1)
    have hLx : L xJ = lift n := by
      rw [map_sum]
      have h1 : ∀ j, L (Finsupp.single ⟨n, j⟩ (lift n (eFin n j).1)) =
          Finsupp.single (eFin n j).1 (lift n (eFin n j).1) := fun j ↦ by
        simp [L, Finsupp.lmapDomain_apply, π]
      simp_rw [h1]
      calc ∑ j : Fin (lift n).support.card, Finsupp.single (eFin n j).1 (lift n (eFin n j).1)
          = ∑ i : {i : I // i ∈ (lift n).support}, Finsupp.single i.1 (lift n i.1) :=
            Equiv.sum_comp (eFin n) (fun i : {i : I // i ∈ (lift n).support} ↦
              Finsupp.single i.1 (lift n i.1))
        _ = ∑ i ∈ (lift n).support, Finsupp.single i (lift n i) :=
            Finset.sum_coe_sort (lift n).support (fun i ↦ Finsupp.single i (lift n i))
        _ = lift n := (lift n).sum_single
    refine ⟨K'.mkQ xJ, ?_⟩
    change K.mkQ (L xJ) = f n
    rw [hLx, hlift]
  exact ⟨J, K', (LinearEquiv.ofInjective q hq_inj).symm.toLinearMap.comp
      (f.codRestrict (LinearMap.range q) hmem),
    (LinearEquiv.ofInjective q hq_inj).symm.injective.comp
      (fun _ _ hab ↦ hf (congrArg Subtype.val hab))⟩

/-- Every module generated by `M` belongs to $\sigma[M]$. -/
theorem IsGeneratedBy.inSigma (h : IsGeneratedBy R M N) : InSigma R M N := by
  obtain ⟨I, f, hf⟩ := h
  exact ⟨I, LinearMap.ker f, (f.quotKerEquivOfSurjective hf).symm.toLinearMap,
    (f.quotKerEquivOfSurjective hf).symm.injective⟩

/-- `M` itself belongs to $\sigma[M]$. -/
theorem inSigma_self : InSigma R M M :=
  InSigma.of_finsupp_quotient (I := Unit) (K := ⊥)
    ((Submodule.quotEquivOfEqBot ⊥ rfl).symm.toLinearMap ∘ₗ
      (Finsupp.uniqueLinearEquiv R M ()).symm.toLinearMap)
    ((Submodule.quotEquivOfEqBot ⊥ rfl).symm.injective.comp
      (Finsupp.uniqueLinearEquiv R M ()).symm.injective)

/-- If `L` embeds into `N` and `N ∈ σ[M]`, then `L ∈ σ[M]`. -/
theorem InSigma.of_injective {L : Type t} [AddCommGroup L] [Module R L]
    (hN : InSigma R M N) (g : L →ₗ[R] N) (hg : Function.Injective g) : InSigma R M L := by
  obtain ⟨I, K, f, hf⟩ := hN
  exact InSigma.of_finsupp_quotient (f ∘ₗ g) (hf.comp hg)

/-- Every quotient of a module in $\sigma[M]$ belongs to $\sigma[M]$. -/
theorem InSigma.quotient (hN : InSigma R M N) (Q : Submodule R N) : InSigma R M (N ⧸ Q) := by
  obtain ⟨I, K, f, hf⟩ := hN
  let K' : Submodule R (I →₀ M) := (Q.map f).comap K.mkQ
  have hKK' : K ≤ K' := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact zero_mem _
  let φ : ((I →₀ M) ⧸ K) →ₗ[R] ((I →₀ M) ⧸ K') := Submodule.liftQ K K'.mkQ fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero K').mpr (hKK' hx))
  have hker : LinearMap.ker (φ ∘ₗ f) = Q := by
    ext x
    have hx : φ (f x) = 0 ↔ f x ∈ Q.map f := by
      obtain ⟨y, hy⟩ := K.mkQ_surjective (f x)
      rw [← hy]
      change K'.mkQ y = 0 ↔ K.mkQ y ∈ Q.map f
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    change φ (f x) = 0 ↔ x ∈ Q
    rw [hx, Submodule.mem_map]
    exact ⟨fun ⟨y, hyQ, hyx⟩ ↦ hf hyx ▸ hyQ, fun hxQ ↦ ⟨x, hxQ, rfl⟩⟩
  exact InSigma.of_finsupp_quotient (Submodule.liftQ Q (φ ∘ₗ f) hker.ge)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' Q (φ ∘ₗ f) hker.symm))

/-- Every subfactor of `M` belongs to $\sigma[M]$. -/
theorem IsSubfactor.inSigma (h : IsSubfactor R M N) : InSigma R M N := by
  rw [isSubfactor_iff_exists_injective] at h
  obtain ⟨K, f, hf⟩ := h
  exact (inSigma_self.quotient K).of_injective f hf

/-- If `L ∈ σ[M]` and `N` is a subfactor of `L`, then `N ∈ σ[M]`. -/
theorem InSigma.of_isSubfactor {L : Type t} [AddCommGroup L] [Module R L]
    (hL : InSigma R M L) (hNL : IsSubfactor R L N) : InSigma R M N := by
  rw [isSubfactor_iff_exists_injective] at hNL
  obtain ⟨Q, f, hf⟩ := hNL
  exact (hL.quotient Q).of_injective f hf

/-- `InSigma` transfers along linear equivalences in its second argument. -/
theorem InSigma.congr {N' : Type t} [AddCommGroup N'] [Module R N']
    (hN : InSigma R M N) (e : N ≃ₗ[R] N') : InSigma R M N' :=
  hN.of_injective e.symm.toLinearMap e.symm.injective

/-- Key induction step for simple subfactors of finite direct sums: if a simple module `S`
embeds into a quotient of `Fin n → N i`, then `S` is a subfactor of `N i` for some `i`. -/
private theorem exists_isSubfactor_of_surjective_pi_fin {n : ℕ} {N : Fin n → Type v}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {Q : Type t} [AddCommGroup Q] [Module R Q]
    (f : ((i : Fin n) → N i) →ₗ[R] Q)
    (hf : Function.Surjective f) {S : Type w} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] (ι : S →ₗ[R] Q) (hι : Function.Injective ι) :
    ∃ i : Fin n, IsSubfactor R (N i) S := by
  induction n generalizing Q with
  | zero =>
    have : Subsingleton Q := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := hf a; obtain ⟨y, rfl⟩ := hf b
      congr 1; funext i; exact i.elim0⟩
    have := IsSimpleModule.nontrivial R S
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    exact absurd (hι (Subsingleton.elim (ι x) (ι y))) hxy
  | succ k ih =>
    let e0 : N 0 →ₗ[R] ((i : Fin (k + 1)) → N i) := LinearMap.single R N 0
    let M₁ : Submodule R Q := LinearMap.range (f ∘ₗ e0)
    by_cases hdisj : LinearMap.range ι ⊓ M₁ = ⊥
    · let π : Q →ₗ[R] Q ⧸ M₁ := M₁.mkQ
      let L : ((i : Fin k) → N i.succ) →ₗ[R] ((i : Fin (k + 1)) → N i) :=
        { toFun := fun g i ↦ Fin.cases 0 g i
          map_add' := fun g₁ g₂ ↦ funext fun i ↦ by
            cases i using Fin.cases with
            | zero => simp
            | succ j => rfl
          map_smul' := fun r g ↦ funext fun i ↦ by
            cases i using Fin.cases with
            | zero => simp
            | succ j => rfl }
      let g : ((i : Fin k) → N i.succ) →ₗ[R] (Q ⧸ M₁) := π ∘ₗ f ∘ₗ L
      have hg : Function.Surjective g := fun z ↦ by
        obtain ⟨q, rfl⟩ := M₁.mkQ_surjective z
        obtain ⟨x, rfl⟩ := hf q
        refine ⟨fun j ↦ x j.succ, ?_⟩
        have hdiff : L (fun j ↦ x j.succ) - x = -e0 (x 0) := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [e0, L]
          · simp [e0, L]
        have hmem : (f ∘ₗ L) (fun j ↦ x j.succ) - f x ∈ M₁ := by
          change f (L (fun j ↦ x j.succ)) - f x ∈ M₁
          rw [← map_sub, hdiff, map_neg]
          exact M₁.neg_mem ⟨x 0, rfl⟩
        exact (Submodule.Quotient.eq M₁).mpr hmem
      have hπ_inj : Function.Injective (π ∘ₗ ι) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro s hs
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hs
        have hmem : ι s ∈ LinearMap.range ι ⊓ M₁ := ⟨⟨s, rfl⟩, hs⟩
        rw [hdisj, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot _).mpr (hι (hmem.trans ι.map_zero.symm))
      obtain ⟨j, hj⟩ := ih (N := fun j ↦ N j.succ) g hg (π ∘ₗ ι) hπ_inj
      exact ⟨j.succ, hj⟩
    · have hS_atom : IsAtom (LinearMap.range ι) :=
        isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (LinearEquiv.ofInjective ι hι).symm)
      have hle : LinearMap.range ι ≤ M₁ :=
        (hS_atom.le_iff.mp inf_le_left).resolve_left hdisj ▸ inf_le_right
      let f₀ : N 0 →ₗ[R] Q := f ∘ₗ e0
      let ι' : S →ₗ[R] M₁ := ι.codRestrict M₁ fun s ↦ hle ⟨s, rfl⟩
      have hι' : Function.Injective ι' := fun _ _ h ↦ hι (congrArg Subtype.val h)
      have hsub : IsSubfactor R (N 0) S :=
        (isSubfactor_iff_exists_injective).mpr
          ⟨LinearMap.ker f₀,
            (f₀.quotKerEquivRange.symm.toLinearMap.comp
              (LinearEquiv.ofEq _ _ rfl).toLinearMap).comp ι',
            f₀.quotKerEquivRange.symm.injective.comp hι'⟩
      exact ⟨0, hsub⟩

/-- Every simple module in $\sigma[M]$ is isomorphic to a subfactor of `M`. -/
theorem isSubfactor_of_inSigma {S : Type w} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] (hS : InSigma R M S) : IsSubfactor R M S := by
  classical
  obtain ⟨I, K, f, hf⟩ := hS
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨b, hb⟩ := K.mkQ_surjective (f s)
  let F : Finset I := b.support
  let eF := F.equivFin
  let incl : (Fin F.card → M) →ₗ[R] (I →₀ M) :=
    { toFun := fun g ↦ ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (g j)
      map_add' := fun g₁ g₂ ↦ by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by simp [Finset.smul_sum] }
  let N : Submodule R ((I →₀ M) ⧸ K) := LinearMap.range (K.mkQ ∘ₗ incl)
  have hmem : f s ∈ N := by
    let g : Fin F.card → M := fun j ↦ b (eF.symm j).1
    have hsum : incl g = b := by
      change ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (b (eF.symm j).1) = b
      calc ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (b (eF.symm j).1)
          = ∑ i : {i : I // i ∈ F}, Finsupp.single i.1 (b i.1) :=
            Equiv.sum_comp eF.symm (fun i : {i : I // i ∈ F} ↦ Finsupp.single i.1 (b i.1))
        _ = ∑ i ∈ F, Finsupp.single i (b i) :=
            Finset.sum_coe_sort F (fun i ↦ Finsupp.single i (b i))
        _ = b := b.sum_single
    exact ⟨g, by change K.mkQ (incl g) = f s; rw [hsum, hb]⟩
  have hle : LinearMap.range f ≤ N := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hs x
    rw [LinearMap.toSpanSingleton_apply, map_smul]
    exact N.smul_mem r hmem
  let ι : S →ₗ[R] N := f.codRestrict N fun x ↦ hle ⟨x, rfl⟩
  have hι : Function.Injective ι := fun _ _ h ↦ hf (congrArg Subtype.val h)
  obtain ⟨_, hsub⟩ :=
    exists_isSubfactor_of_surjective_pi_fin (N := fun _ : Fin F.card ↦ M)
      (K.mkQ ∘ₗ incl).rangeRestrict (K.mkQ ∘ₗ incl).surjective_rangeRestrict ι hι
  exact hsub

/-- Characterization of co-Kasch modules via simple modules in $\sigma[M]$:
1. `M` is co-Kasch;
2. every simple module in $\sigma[M]$ is a homomorphic image of `M`;
3. every simple module in $\sigma[M]$ is `M`-generated. -/
theorem isCoKasch_tfae_inSigma :
    List.TFAE [
      IsCoKasch R M,
      ∀ (S : Type u) [AddCommGroup S] [Module R S],
        IsSimpleModule R S → InSigma R M S → ∃ f : M →ₗ[R] S, Function.Surjective f,
      ∀ (S : Type u) [AddCommGroup S] [Module R S],
        IsSimpleModule R S → InSigma R M S → IsGeneratedBy R M S
    ] := by
  tfae_have 1 → 2 := fun hM S _ _ _ hS ↦
    hM.exists_surjective_of_isSubfactor (isSubfactor_of_inSigma hS)
  tfae_have 2 → 3 := fun h S _ _ hS hsig ↦ by
    obtain ⟨f, hf⟩ := h S hS hsig
    exact IsGeneratedBy.of_surjective_finsupp
      (f ∘ₗ (Finsupp.uniqueLinearEquiv R M ()).toLinearMap)
      (hf.comp (Finsupp.uniqueLinearEquiv R M ()).surjective)
  tfae_have 3 → 1 := fun h ↦ (isCoKasch_iff_forall_isSubfactor).mpr fun S _ _ _ hsub ↦ by
    obtain ⟨I, f, hf⟩ := h S inferInstance hsub.inSigma
    have := IsSimpleModule.nontrivial R S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨x, hx⟩ := hf s
    have hnot : ∃ i : I, f (Finsupp.single i (x i)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hs
      rw [← hx, ← x.sum_single, Finsupp.sum, map_sum, Finset.sum_eq_zero fun i _ ↦ hall i]
    obtain ⟨i, hi⟩ := hnot
    exact exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr
      ⟨⟨f ∘ₗ Finsupp.lsingle i, 0, fun h0 ↦ hi (LinearMap.congr_fun h0 (x i))⟩⟩
  tfae_finish

/-- Every simple module (in any universe) in $\sigma[M]$ is a homomorphic image of a co-Kasch
module `M`. -/
theorem IsCoKasch.exists_surjective_of_inSigma (hM : IsCoKasch R M) {S : Type w}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (hS : InSigma R M S) :
    ∃ f : M →ₗ[R] S, Function.Surjective f :=
  hM.exists_surjective_of_isSubfactor (isSubfactor_of_inSigma hS)

/-- Every simple module (in any universe) in $\sigma[M]$ is generated by a co-Kasch module `M`. -/
theorem IsCoKasch.isGeneratedBy_of_inSigma (hM : IsCoKasch R M) {S : Type w}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (hS : InSigma R M S) :
    IsGeneratedBy R M S := by
  obtain ⟨f, hf⟩ := hM.exists_surjective_of_inSigma hS
  exact IsGeneratedBy.of_surjective_finsupp
    (f ∘ₗ (Finsupp.uniqueLinearEquiv R M ()).toLinearMap)
    (hf.comp (Finsupp.uniqueLinearEquiv R M ()).surjective)

end SigmaM

section RelativeProjective

variable (R : Type u) [Ring R]

/-- A module `P` is **`M`-projective** if every homomorphism `P →ₗ[R] N` lifts along any
surjection `M →ₗ[R] N`. -/
class IsRelativeProjective (P : Type v) (M : Type w)
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] : Prop where
  /-- Any linear map `P →ₗ[R] N` lifts across any surjective linear map `M →ₗ[R] N`. -/
  lifting : ∀ {N : Type w} [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) (f : P →ₗ[R] N),
    Function.Surjective g → ∃ h : P →ₗ[R] M, g ∘ₗ h = f

variable {R}

/-- Universe-polymorphic lifting property of an `M`-projective module `P`. -/
theorem IsRelativeProjective.lifting_univ {P : Type v} {M : Type w} {N : Type t}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hP : IsRelativeProjective R P M) (g : M →ₗ[R] N) (f : P →ₗ[R] N)
    (hg : Function.Surjective g) : ∃ h : P →ₗ[R] M, g ∘ₗ h = f := by
  let e : (M ⧸ LinearMap.ker g) ≃ₗ[R] N := g.quotKerEquivOfSurjective hg
  obtain ⟨h, hh⟩ := hP.lifting (LinearMap.ker g).mkQ (e.symm.toLinearMap ∘ₗ f)
    (Submodule.mkQ_surjective _)
  refine ⟨h, LinearMap.ext fun p ↦ ?_⟩
  have h1 := LinearMap.congr_fun hh p
  have h2 := congrArg e h1
  simpa [e] using h2

/-- Every projective module is `M`-projective for any module `M`. -/
theorem IsRelativeProjective.of_projective {P : Type v} (M : Type w)
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module.Projective R P] :
    IsRelativeProjective R P M where
  lifting g f hg := Module.projective_lifting_property g f hg

/-- `M`-projectivity is inherited by quotients of `M`. -/
theorem IsRelativeProjective.of_quotient {P : Type v} {M : Type w} {M' : Type t}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (hP : IsRelativeProjective R P M) (π : M →ₗ[R] M') (hπ : Function.Surjective π) :
    IsRelativeProjective R P M' where
  lifting g f hg := by
    obtain ⟨h, hh⟩ := hP.lifting_univ (g ∘ₗ π) f (hg.comp hπ)
    exact ⟨π ∘ₗ h, by rwa [← LinearMap.comp_assoc]⟩

/-- `M`-projectivity is inherited by submodules of `M` (via the pushout `(M × N) ⧸ K`). -/
theorem IsRelativeProjective.of_injective {P : Type v} {M : Type w} {M' : Type t}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (hP : IsRelativeProjective R P M) (ι : M' →ₗ[R] M) (hι : Function.Injective ι) :
    IsRelativeProjective R P M' where
  lifting {N} _ _ g f hg := by
    let α : M' →ₗ[R] (M × N) := ι.prod (-g)
    let K : Submodule R (M × N) := LinearMap.range α
    let jM : M →ₗ[R] ((M × N) ⧸ K) := K.mkQ ∘ₗ LinearMap.inl R M N
    let jN : N →ₗ[R] ((M × N) ⧸ K) := K.mkQ ∘ₗ LinearMap.inr R M N
    have hjM_surj : Function.Surjective jM := fun z ↦ by
      obtain ⟨⟨m, n⟩, rfl⟩ := K.mkQ_surjective z
      obtain ⟨m', hm'⟩ := hg n
      refine ⟨m + ι m', (Submodule.Quotient.eq K).mpr ⟨m', Prod.ext ?_ ?_⟩⟩
      · simp [α]
      · simp [α, hm']
    obtain ⟨hM, hhM⟩ := hP.lifting_univ jM (jN ∘ₗ f) hjM_surj
    have hmem (p : P) : ∃ m' : M', ι m' = hM p ∧ g m' = f p := by
      have heq := LinearMap.congr_fun hhM p
      change K.mkQ (hM p, 0) = K.mkQ (0, f p) at heq
      obtain ⟨m', hm'⟩ := (Submodule.Quotient.eq K).mp heq
      refine ⟨m', ?_, ?_⟩
      · have h1 := congrArg Prod.fst hm'
        simpa [α] using h1
      · have h2 := congrArg Prod.snd hm'
        simpa [α, sub_eq_zero] using h2
    choose h hιh hgh using hmem
    refine ⟨{
      toFun := h
      map_add' := fun p₁ p₂ ↦ hι (by rw [map_add, hιh, hιh, hιh, map_add])
      map_smul' := fun r p ↦ hι (by rw [map_smul, hιh, hιh, map_smul]; rfl)
    }, LinearMap.ext fun p ↦ hgh p⟩

/-- If `P` is `M₁`-projective and `M₂`-projective, then `P` is `(M₁ × M₂)`-projective. -/
theorem IsRelativeProjective.prod {P : Type v} {M₁ : Type w} {M₂ : Type t}
    [AddCommGroup P] [Module R P] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (h₁ : IsRelativeProjective R P M₁) (h₂ : IsRelativeProjective R P M₂) :
    IsRelativeProjective R P (M₁ × M₂) where
  lifting {N} _ _ g f hg := by
    let N₁ : Submodule R N := LinearMap.range (g ∘ₗ LinearMap.inl R M₁ M₂)
    let g₂ : M₂ →ₗ[R] (N ⧸ N₁) := N₁.mkQ ∘ₗ g ∘ₗ LinearMap.inr R M₁ M₂
    have hg₂ : Function.Surjective g₂ := fun z ↦ by
      obtain ⟨n, rfl⟩ := N₁.mkQ_surjective z
      obtain ⟨⟨m₁, m₂⟩, hm⟩ := hg n
      refine ⟨m₂, (Submodule.Quotient.eq N₁).mpr ?_⟩
      change g (0, m₂) - n ∈ N₁
      have hsub : g (0, m₂) - n = -g (m₁, 0) := by
        rw [← hm, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← map_add]
        simp [sub_self]
      rw [hsub]
      exact N₁.neg_mem ⟨m₁, rfl⟩
    obtain ⟨h₂', hh₂⟩ := h₂.lifting_univ g₂ (N₁.mkQ ∘ₗ f) hg₂
    let f₁ : P →ₗ[R] N₁ :=
      { toFun := fun p ↦ ⟨f p - g (0, h₂' p), by
          have := LinearMap.congr_fun hh₂ p
          exact (Submodule.Quotient.eq N₁).mp this.symm⟩
        map_add' := fun p₁ p₂ ↦ Subtype.ext (by
          change f (p₁ + p₂) - g (0, h₂' (p₁ + p₂)) =
            (f p₁ - g (0, h₂' p₁)) + (f p₂ - g (0, h₂' p₂))
          rw [map_add, map_add, show ((0 : M₁), h₂' p₁ + h₂' p₂) = (0, h₂' p₁) + (0, h₂' p₂) from
            by ext <;> simp, map_add]
          abel)
        map_smul' := fun r p ↦ Subtype.ext (by
          change f (r • p) - g (0, h₂' (r • p)) = r • (f p - g (0, h₂' p))
          rw [map_smul, map_smul, show ((0 : M₁), r • h₂' p) = r • ((0 : M₁), h₂' p) from
            by ext <;> simp, map_smul, smul_sub]) }
    let g₁ : M₁ →ₗ[R] N₁ := (g ∘ₗ LinearMap.inl R M₁ M₂).rangeRestrict
    obtain ⟨h₁', hh₁⟩ :=
      h₁.lifting_univ g₁ f₁ (g ∘ₗ LinearMap.inl R M₁ M₂).surjective_rangeRestrict
    refine ⟨h₁'.prod h₂', LinearMap.ext fun p ↦ ?_⟩
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hh₁ p)
    change g (h₁' p, 0) = f p - g (0, h₂' p) at h1
    change g (h₁' p, h₂' p) = f p
    rw [show (h₁' p, h₂' p) = (h₁' p, 0) + (0, h₂' p) by ext <;> simp, map_add, h1, sub_add_cancel]

/-- If `P` is `M`-projective, then `P` is `(Fin n → M)`-projective for every `n : ℕ`. -/
theorem IsRelativeProjective.pi_fin {P : Type v} {M : Type w}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hP : IsRelativeProjective R P M) (n : ℕ) : IsRelativeProjective R P (Fin n → M) := by
  induction n with
  | zero =>
    let e0 : (Fin 0 → M) ≃ₗ[R] PUnit.{w + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun x ↦ funext fun i ↦ i.elim0
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hP0 : IsRelativeProjective R P PUnit.{w + 1} :=
      hP.of_quotient (0 : M →ₗ[R] PUnit.{w + 1}) (fun _ ↦ ⟨0, rfl⟩)
    exact hP0.of_quotient e0.symm.toLinearMap e0.symm.surjective
  | succ k ih =>
    let e : (M × (Fin k → M)) ≃ₗ[R] (Fin (k + 1) → M) :=
      { toFun := fun ⟨m, g⟩ ↦ Fin.cons m g
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun ⟨m, g⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
        map_add' := fun ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ ↦ funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
        map_smul' := fun r ⟨m, g⟩ ↦ funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
    have hprod : IsRelativeProjective R P (M × (Fin k → M)) := hP.prod ih
    exact hprod.of_quotient e.toLinearMap e.surjective

end RelativeProjective

section Generator

/-- A module `P` is a **generator for $\sigma[M]$** if `P` belongs to $\sigma[M]$ and generates
every module in $\sigma[M]$. -/
def IsGeneratorForSigma (R : Type u) [Ring R] (M : Type w) (P : Type v)
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] : Prop :=
  InSigma R M P ∧
    ∀ (N : Type w) [AddCommGroup N] [Module R N], InSigma R M N → IsGeneratedBy R P N

variable {R : Type u} [Ring R]

theorem isGeneratorForSigma_def {P : Type v} {M : Type w}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] :
    IsGeneratorForSigma R M P ↔
      InSigma R M P ∧
        ∀ (N : Type w) [AddCommGroup N] [Module R N], InSigma R M N → IsGeneratedBy R P N :=
  by rfl

/-- Core generation step: if `P` is `M`-projective and maps nontrivially onto every simple module
in $\sigma[M]$, then `P` generates every module in $\sigma[M]$. -/
private theorem isGeneratedBy_of_isRelativeProjective_of_forall_simple {P : Type v} {M : Type w}
    {N : Type t} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hP : IsRelativeProjective R P M)
    (hsim : ∀ (S : Type u) [AddCommGroup S] [Module R S],
      IsSimpleModule R S → InSigma R M S → Nontrivial (P →ₗ[R] S))
    (hN : InSigma R M N) : IsGeneratedBy R P N := by
  classical
  refine isGeneratedBy_iff_iSup_range_eq_top.mpr (eq_top_iff.mpr fun x _ ↦ ?_)
  let T : Submodule R N := ⨆ f : P →ₗ[R] N, LinearMap.range f
  change x ∈ T
  by_contra hx
  let A : Submodule R N := Submodule.span R {x}
  let K : Submodule R A := T.comap A.subtype
  have hK_ne : K ≠ ⊤ := fun htop ↦ hx <| by
    have : (⟨x, Submodule.mem_span_singleton_self x⟩ : A) ∈ K := htop ▸ Submodule.mem_top
    simpa [K] using this
  have hA_fin : Module.Finite R A := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
  obtain ⟨L, hL_coatom, hKL⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK_ne
  let S := A ⧸ L
  have hS_simple : IsSimpleModule R S := isSimpleModule_iff_isCoatom.mpr hL_coatom
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS_simple
  have : IsSimpleModule R (R ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have hS_sigma : InSigma R M (R ⧸ 𝔪) :=
    (hN.of_isSubfactor ((isSubfactor_submodule A).quotient L)).congr e
  obtain ⟨φ₀, hφ₀⟩ := exists_surjective_iff_nontrivial_linearMap_of_isSimpleModule.mpr
    (hsim (R ⧸ 𝔪) inferInstance hS_sigma)
  let φ : P →ₗ[R] S := e.symm.toLinearMap ∘ₗ φ₀
  have hφ_surj : Function.Surjective φ := e.symm.surjective.comp hφ₀
  obtain ⟨I, K₀, ι₀, hι₀⟩ := hN
  obtain ⟨b, hb⟩ := K₀.mkQ_surjective (ι₀ x)
  let F : Finset I := b.support
  let eF := F.equivFin
  let incl : (Fin F.card → M) →ₗ[R] (I →₀ M) :=
    { toFun := fun g ↦ ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (g j)
      map_add' := fun g₁ g₂ ↦ by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by simp [Finset.smul_sum] }
  let B : Submodule R ((I →₀ M) ⧸ K₀) := LinearMap.range (K₀.mkQ ∘ₗ incl)
  have hb_mem : ι₀ x ∈ B := by
    let g : Fin F.card → M := fun j ↦ b (eF.symm j).1
    have hsum : incl g = b := by
      change ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (b (eF.symm j).1) = b
      calc ∑ j : Fin F.card, Finsupp.single (eF.symm j).1 (b (eF.symm j).1)
          = ∑ i : {i : I // i ∈ F}, Finsupp.single i.1 (b i.1) :=
            Equiv.sum_comp eF.symm (fun i : {i : I // i ∈ F} ↦ Finsupp.single i.1 (b i.1))
        _ = ∑ i ∈ F, Finsupp.single i (b i) :=
            Finset.sum_coe_sort F (fun i ↦ Finsupp.single i (b i))
        _ = b := b.sum_single
    exact ⟨g, by change K₀.mkQ (incl g) = ι₀ x; rw [hsum, hb]⟩
  have hleB : LinearMap.range (ι₀ ∘ₗ A.subtype) ≤ B := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change ι₀ (r • x) ∈ B
    rw [map_smul]
    exact B.smul_mem r hb_mem
  have hP_fin : IsRelativeProjective R P (Fin F.card → M) := hP.pi_fin F.card
  have hP_B : IsRelativeProjective R P B :=
    hP_fin.of_quotient (K₀.mkQ ∘ₗ incl).rangeRestrict
      (K₀.mkQ ∘ₗ incl).surjective_rangeRestrict
  let embA : A →ₗ[R] B := (ι₀ ∘ₗ A.subtype).codRestrict B fun a ↦ hleB ⟨a, rfl⟩
  have hembA : Function.Injective embA := fun _ _ h ↦
    A.subtype_injective (hι₀ (congrArg Subtype.val h))
  have hP_A : IsRelativeProjective R P A := hP_B.of_injective embA hembA
  obtain ⟨ψ, hψ⟩ := hP_A.lifting_univ L.mkQ φ L.mkQ_surjective
  have hrange : LinearMap.range (A.subtype ∘ₗ ψ) ≤ T :=
    le_iSup (fun f : P →ₗ[R] N ↦ LinearMap.range f) (A.subtype ∘ₗ ψ)
  have hL_top : LinearMap.range ψ ≤ L := fun a ⟨p, hp⟩ ↦ by
    have haT : a.1 ∈ T := hrange ⟨p, by simp [hp]⟩
    exact hKL (by simpa [K] using haT)
  have hφ0 : φ = 0 := LinearMap.ext fun p ↦ by
    have h1 := LinearMap.congr_fun hψ p
    rw [← h1]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (hL_top ⟨p, rfl⟩)
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨p, hp⟩ := hφ_surj s
  exact hs (hp ▸ by simp [hφ0])

/-- Every generator `P` for $\sigma[M]$ is unconditionally a co-Kasch module. -/
theorem IsGeneratorForSigma.isCoKasch {P : Type v} {M : Type w}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hgen : IsGeneratorForSigma R M P) : IsCoKasch R P := by
  refine ((isCoKasch_tfae_inSigma (R := R) (M := P)).out 1 3).mpr ?_
  intro S _ _ _ hSP
  have hSM : InSigma R M S := hgen.1.of_isSubfactor (isSubfactor_of_inSigma hSP)
  obtain ⟨_, T, ⟨eT⟩⟩ := (isSubfactor_def R M S).mp (isSubfactor_of_inSigma hSM)
  have hT_gen : IsGeneratedBy R P T := hgen.2 T (isSubfactor_submodule T).of_quotient.inSigma
  have hT_top := isGeneratedBy_iff_iSup_range_eq_top.mp hT_gen
  refine isGeneratedBy_iff_iSup_range_eq_top.mpr (eq_top_iff.mpr fun s _ ↦ ?_)
  have heTs : eT s ∈ ⨆ f : P →ₗ[R] T, LinearMap.range f := hT_top ▸ Submodule.mem_top
  have hle : (⨆ f : P →ₗ[R] T, LinearMap.range f).map eT.symm.toLinearMap ≤
      ⨆ g : P →ₗ[R] S, LinearMap.range g :=
    Submodule.map_le_iff_le_comap.mpr <| iSup_le fun f _ ⟨p, hp⟩ ↦ by
      rw [Submodule.mem_comap, ← hp]
      exact Submodule.mem_iSup_of_mem (eT.symm.toLinearMap ∘ₗ f) ⟨p, rfl⟩
  exact hle ⟨eT s, heTs, eT.symm_apply_apply s⟩

/-- A `P`-projective module `P` is co-Kasch if and only if `P` is a generator for $\sigma[P]$. -/
theorem IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective_self
    {P : Type v} [AddCommGroup P] [Module R P] (hP : IsRelativeProjective R P P) :
    IsCoKasch R P ↔ IsGeneratorForSigma R P P :=
  ⟨fun hck ↦ ⟨inSigma_self, fun _ _ _ hN ↦ isGeneratedBy_of_isRelativeProjective_of_forall_simple hP
    (fun _ _ _ _ hS ↦ hck.nontrivial_linearMap_of_isSubfactor
      (isSubfactor_of_inSigma hS)) hN⟩,
    IsGeneratorForSigma.isCoKasch⟩

/-- Every module in $\sigma[P]$ (in any universe `t`) is generated by a `P`-projective co-Kasch
module `P`. -/
theorem IsCoKasch.isGeneratedBy_of_isRelativeProjective_self
    {P : Type v} {N : Type t} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    (hP : IsRelativeProjective R P P) (hck : IsCoKasch R P) (hN : InSigma R P N) :
    IsGeneratedBy R P N :=
  isGeneratedBy_of_isRelativeProjective_of_forall_simple hP
    (fun _ _ _ _ hS ↦ hck.nontrivial_linearMap_of_isSubfactor
      (isSubfactor_of_inSigma hS)) hN

/-- A projective module `P` is co-Kasch if and only if `P` is a generator for $\sigma[P]$. -/
theorem IsCoKasch.iff_isGeneratorForSigma_of_projective
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P] :
    IsCoKasch R P ↔ IsGeneratorForSigma R P P :=
  IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective_self
    (IsRelativeProjective.of_projective P)

/-- If `P` is an `M`-projective object of $\sigma[M]$ and every simple module in $\sigma[M]$
belongs to $\sigma[P]$, then `P` is co-Kasch if and only if `P` is a generator for $\sigma[M]$. -/
theorem IsCoKasch.iff_isGeneratorForSigma_of_isRelativeProjective
    {P : Type v} {M : Type w} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hP : IsRelativeProjective R P M) (hPM : InSigma R M P)
    (hsim : ∀ (S : Type u) [AddCommGroup S] [Module R S],
      IsSimpleModule R S → InSigma R M S → InSigma R P S) :
    IsCoKasch R P ↔ IsGeneratorForSigma R M P :=
  ⟨fun hck ↦ ⟨hPM, fun _ _ _ hN ↦ isGeneratedBy_of_isRelativeProjective_of_forall_simple hP
    (fun S _ _ _ hS ↦ hck.nontrivial_linearMap_of_isSubfactor
      (isSubfactor_of_inSigma (hsim S inferInstance hS))) hN⟩,
    IsGeneratorForSigma.isCoKasch⟩

end Generator

section DirectSumAndQuotient

variable {R : Type u} [Ring R]

/-- Every direct sum (`DFinsupp`) of co-Kasch modules is co-Kasch. -/
theorem IsCoKasch.dfinsupp {ι : Type t} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (hM : ∀ i, IsCoKasch R (M i)) :
    IsCoKasch R (Π₀ i : ι, M i) := by
  classical
  refine isCoKasch_iff.mpr fun K S hS ↦ ?_
  have := IsSimpleModule.nontrivial R S
  obtain ⟨⟨z, _⟩, hzne⟩ := exists_ne (0 : S)
  obtain ⟨b, hb⟩ := K.mkQ_surjective z
  let F : Finset ι := b.support
  let eF := F.equivFin
  let incl : ((j : Fin F.card) → M (eF.symm j).1) →ₗ[R] (Π₀ i : ι, M i) :=
    { toFun := fun g ↦ ∑ j : Fin F.card, DFinsupp.single (eF.symm j).1 (g j)
      map_add' := fun g₁ g₂ ↦ by simp [DFinsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by simp [DFinsupp.single_smul, Finset.smul_sum] }
  let N : Submodule R ((Π₀ i : ι, M i) ⧸ K) := LinearMap.range (K.mkQ ∘ₗ incl)
  have hmem : z ∈ N := by
    let g : (j : Fin F.card) → M (eF.symm j).1 := fun j ↦ b (eF.symm j).1
    have hsum : incl g = b := by
      change ∑ j : Fin F.card, DFinsupp.single (eF.symm j).1 (b (eF.symm j).1) = b
      calc ∑ j : Fin F.card, DFinsupp.single (eF.symm j).1 (b (eF.symm j).1)
          = ∑ i : {i : ι // i ∈ F}, DFinsupp.single i.1 (b i.1) :=
            Equiv.sum_comp eF.symm (fun i : {i : ι // i ∈ F} ↦ DFinsupp.single i.1 (b i.1))
        _ = ∑ i ∈ F, DFinsupp.single i (b i) :=
            Finset.sum_coe_sort F (fun i ↦ DFinsupp.single i (b i))
        _ = b := DFinsupp.sum_single
    exact ⟨g, by change K.mkQ (incl g) = z; rw [hsum, hb]⟩
  have hle : S ≤ N := by
    rintro x hx
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hzne ⟨x, hx⟩
    have hrx : x = r • z := congrArg Subtype.val hr.symm
    rw [hrx]
    exact N.smul_mem r hmem
  let ιS : S →ₗ[R] N := S.subtype.codRestrict N fun x ↦ hle x.2
  have hιS : Function.Injective ιS := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : N → _) h)
  obtain ⟨j, hj⟩ :=
    exists_isSubfactor_of_surjective_pi_fin (N := fun j : Fin F.card ↦ M (eF.symm j).1)
      (K.mkQ ∘ₗ incl).rangeRestrict (K.mkQ ∘ₗ incl).surjective_rangeRestrict ιS hιS
  obtain ⟨f, hf⟩ := (hM (eF.symm j).1).exists_surjective_of_isSubfactor hj
  have hsurj : Function.Surjective (DFinsupp.lapply (eF.symm j).1 : (Π₀ i, M i) →ₗ[R] _) :=
    fun y ↦ ⟨DFinsupp.single (eF.symm j).1 y, DFinsupp.single_eq_same⟩
  exact ⟨f ∘ₗ DFinsupp.lapply (eF.symm j).1, hf.comp hsurj⟩

/-- Every `DirectSum` (`DirectSum ι M`) of co-Kasch modules is co-Kasch. -/
theorem IsCoKasch.directSum {ι : Type t} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (hM : ∀ i, IsCoKasch R (M i)) :
    IsCoKasch R (DirectSum ι M) :=
  IsCoKasch.dfinsupp hM

/-- Binary product of two co-Kasch modules is co-Kasch. -/
theorem IsCoKasch.prod {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (h₁ : IsCoKasch R M₁) (h₂ : IsCoKasch R M₂) :
    IsCoKasch R (M₁ × M₂) := by
  refine isCoKasch_iff.mpr fun K S hS ↦ ?_
  have := IsSimpleModule.nontrivial R S
  let N : Fin 2 → Type (max v w)
    | ⟨0, _⟩ => ULift.{w} M₁
    | ⟨1, _⟩ => ULift.{v} M₂
  let _ : ∀ i, AddCommGroup (N i)
    | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (ULift.{w} M₁))
    | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (ULift.{v} M₂))
  let _ : ∀ i, Module R (N i)
    | ⟨0, _⟩ => inferInstanceAs (Module R (ULift.{w} M₁))
    | ⟨1, _⟩ => inferInstanceAs (Module R (ULift.{v} M₂))
  let f : ((i : Fin 2) → N i) →ₗ[R] (M₁ × M₂) :=
    { toFun := fun g ↦ ((g 0).down, (g 1).down)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Surjective f := fun ⟨x, y⟩ ↦
    ⟨fun i ↦ match i with | ⟨0, _⟩ => ULift.up x | ⟨1, _⟩ => ULift.up y, by ext <;> rfl⟩
  obtain ⟨i, hi⟩ := exists_isSubfactor_of_surjective_pi_fin (N := N)
    (K.mkQ ∘ₗ f) (K.mkQ_surjective.comp hf) S.subtype S.injective_subtype
  fin_cases i
  · have hM₁ : IsCoKasch R (ULift.{w} M₁) := (isCoKasch_congr ULift.moduleEquiv.symm).mp h₁
    obtain ⟨g, hg⟩ := hM₁.exists_surjective_of_isSubfactor hi
    exact ⟨g ∘ₗ ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.fst R M₁ M₂,
      hg.comp (ULift.moduleEquiv.symm.surjective.comp LinearMap.fst_surjective)⟩
  · have hM₂ : IsCoKasch R (ULift.{v} M₂) := (isCoKasch_congr ULift.moduleEquiv.symm).mp h₂
    obtain ⟨g, hg⟩ := hM₂.exists_surjective_of_isSubfactor hi
    exact ⟨g ∘ₗ ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.snd R M₁ M₂,
      hg.comp (ULift.moduleEquiv.symm.surjective.comp LinearMap.snd_surjective)⟩

/-- If `M` is co-Kasch and `K ≤ Module.jacobson R M`, then `M ⧸ K` is co-Kasch. -/
theorem IsCoKasch.quotient_of_le_jacobson {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsCoKasch R M) {K : Submodule R M} (hK : K ≤ Module.jacobson R M) :
    IsCoKasch R (M ⧸ K) := by
  refine isCoKasch_iff.mpr fun L S hS ↦ ?_
  have hsub : IsSubfactor R M S := (isSubfactor_submodule S).of_quotient.of_quotient
  obtain ⟨f, hf⟩ := hM.exists_surjective_of_isSubfactor hsub
  have hker_coatom : IsCoatom (LinearMap.ker f) :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr (f.quotKerEquivOfSurjective hf))
  have hjac_le : Module.jacobson R M ≤ LinearMap.ker f := sInf_le hker_coatom
  exact ⟨Submodule.liftQ K f (hK.trans hjac_le), fun s ↦ let ⟨m, hm⟩ := hf s; ⟨K.mkQ m, hm⟩⟩

end DirectSumAndQuotient

section NonClosureAndProp26Counterexamples

/-- Helper: `ℤ ⧸ Ideal.span {(p : ℤ)}` embeds as a simple subfactor of `ℚ` for any prime `p`. -/
private theorem isSubfactor_rat_quotient_prime {p : ℕ} (hp : Nat.Prime p) :
    IsSubfactor ℤ ℚ (ℤ ⧸ Ideal.span {(p : ℤ)}) ∧
      IsSimpleModule ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) := by
  let ι : ℤ →ₗ[ℤ] ℚ := Int.castAddHom ℚ |>.toIntLinearMap
  have hι : Function.Injective ι := Int.cast_injective
  let K : Submodule ℤ ℚ := Submodule.map ι (Ideal.span {(p : ℤ)})
  have hker : LinearMap.ker (K.mkQ ∘ₗ ι) = Ideal.span {(p : ℤ)} := by
    ext n
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, K]
    change (ι n ∈ Submodule.map ι (Ideal.span {(p : ℤ)})) ↔ n ∈ Ideal.span {(p : ℤ)}
    exact ⟨fun ⟨m, hm, hmn⟩ ↦ hι hmn ▸ hm, fun hn ↦ ⟨n, hn, rfl⟩⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  refine ⟨isSubfactor_iff_exists_injective.mpr
    ⟨K, Submodule.liftQ _ (K.mkQ ∘ₗ ι) hker.ge,
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ (K.mkQ ∘ₗ ι) hker.symm)⟩,
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)⟩

/-- The `ℤ`-module `ℤ × ℚ` is co-Kasch. -/
theorem isCoKasch_int_prod_rat : IsCoKasch ℤ (ℤ × ℚ) :=
  IsCoKasch.ring_prod ℚ

/-- The `ℤ`-module `ℚ` is not co-Kasch, witnessing that co-Kasch modules are closed under neither
direct summands nor homomorphic images. -/
theorem not_isCoKasch_rat : ¬ IsCoKasch ℤ ℚ := by
  intro hQ
  obtain ⟨hsub, hsim⟩ := isSubfactor_rat_quotient_prime Nat.prime_two
  obtain ⟨f, hf⟩ := hQ.exists_surjective_of_isSubfactor hsub
  have := @IsSimpleModule.nontrivial ℤ _ _ _ _ hsim
  obtain ⟨s, hs⟩ := exists_ne (0 : ℤ ⧸ Ideal.span {(2 : ℤ)})
  obtain ⟨q, rfl⟩ := hf s
  apply hs
  have h2 : (2 : ℤ) • f (q / 2) = 0 := by
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (f (q / 2))
    rw [← hn]
    change (Ideal.span {(2 : ℤ)}).mkQ ((2 : ℤ) • n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, zsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨n, rfl⟩
  calc f q = f ((2 : ℤ) • (q / 2)) := by congr 1; rw [zsmul_eq_mul]; ring
    _ = (2 : ℤ) • f (q / 2) := map_zsmul f 2 (q / 2)
    _ = 0 := h2

/-- Over the commutative semisimple ring `R = ℚ × ℚ`, the principal ideal `P = Ideal.span {(1, 0)}`
is nontrivial, finitely generated projective (hence `M`-projective for `M = R`), belongs to
$\sigma[M]$, and is co-Kasch, yet `P` fails to generate `N = Ideal.span {(0, 1)} ∈ σ[M]` and is
therefore not a generator for $\sigma[M]$. -/
theorem exists_counterexample_prop_2_6 :
    ∃ (R : Type) (_ : CommRing R) (P M N : Type) (_ : AddCommGroup P) (_ : Module R P)
      (_ : AddCommGroup M) (_ : Module R M) (_ : AddCommGroup N) (_ : Module R N),
      Nontrivial P ∧ Nontrivial M ∧ Nontrivial N ∧
      Module.Projective R P ∧ IsRelativeProjective R P M ∧ InSigma R M P ∧
      IsCoKasch R P ∧ InSigma R M N ∧ ¬ IsGeneratedBy R P N ∧ ¬ IsGeneratorForSigma R M P := by
  let P := (Ideal.span {((1 : ℚ), (0 : ℚ))} : Ideal (ℚ × ℚ))
  let N := (Ideal.span {((0 : ℚ), (1 : ℚ))} : Ideal (ℚ × ℚ))
  have hP_nt : Nontrivial P := ⟨⟨((1 : ℚ), 0), Ideal.mem_span_singleton_self _⟩, 0,
    fun h ↦ one_ne_zero (congrArg (fun x : P ↦ x.1.1) h)⟩
  have hN_nt : Nontrivial N := ⟨⟨(0, (1 : ℚ)), Ideal.mem_span_singleton_self _⟩, 0,
    fun h ↦ one_ne_zero (congrArg (fun x : N ↦ x.1.2) h)⟩
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ one_ne_zero <| by
    have : (((1 : ℚ), (0 : ℚ)) : ℚ × ℚ) ∈ (⊥ : Ideal (ℚ × ℚ)) :=
      hbot ▸ Ideal.mem_span_singleton_self _
    exact congrArg Prod.fst ((Submodule.mem_bot _).mp this)
  have hP_proj : Module.Projective (ℚ × ℚ) P := by
    let s : P →ₗ[ℚ × ℚ] (ℚ × ℚ) := P.subtype
    let r : (ℚ × ℚ) →ₗ[ℚ × ℚ] P :=
      { toFun := fun x ↦ ⟨(x.1, 0), Ideal.mem_span_singleton.mpr ⟨(x.1, 0), by ext <;> simp⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
        map_smul' := fun a x ↦ Subtype.ext (by ext <;> simp) }
    have hrs : r ∘ₗ s = LinearMap.id := LinearMap.ext fun p ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp p.2
      have hp2 : p.1.2 = 0 := by
        have := congrArg Prod.snd hc
        simpa using this
      ext
      · rfl
      · exact hp2.symm
    exact Module.Projective.of_split s r hrs
  have hP_simple : IsSimpleModule (ℚ × ℚ) P := by
    rw [isSimpleModule_iff_isAtom]
    refine ⟨hP_ne_bot, fun K hK ↦ ?_⟩
    by_contra hK_ne
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hK.le hxK)
    have hx2 : x.2 = 0 := by
      have := congrArg Prod.snd hc
      simpa using this
    have hx1 : x.1 ≠ 0 := fun h1 ↦ hx0 (Prod.ext h1 hx2)
    apply hK.ne
    refine le_antisymm hK.le fun y hyP ↦ ?_
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hyP
    have hy2 : y.2 = 0 := by
      have := congrArg Prod.snd hd
      simpa using this
    have hy_eq : y = (y.1 * x.1⁻¹, (0 : ℚ)) • x := by
      ext
      · change y.1 = (y.1 * x.1⁻¹) * x.1
        field_simp [hx1]
      · simp [hy2]
    rw [hy_eq]
    exact K.smul_mem _ hxK
  have : IsSimpleModule (ℚ × ℚ) P := hP_simple
  have hP_ck : IsCoKasch (ℚ × ℚ) P := IsCoKasch.of_isSemisimpleModule P
  have : Module.Projective (ℚ × ℚ) P := hP_proj
  have hP_rel : IsRelativeProjective (ℚ × ℚ) P (ℚ × ℚ) :=
    IsRelativeProjective.of_projective (ℚ × ℚ)
  have hnot_gen : ¬ IsGeneratedBy (ℚ × ℚ) P N := by
    rw [isGeneratedBy_iff_iSup_range_eq_top]
    intro htop
    have hmem : (⟨(0, 1), Ideal.mem_span_singleton_self _⟩ : N) ∈
        ⨆ f : P →ₗ[ℚ × ℚ] N, LinearMap.range f := htop ▸ Submodule.mem_top
    have hzero : ∀ f : P →ₗ[ℚ × ℚ] N, LinearMap.range f = ⊥ := fun f ↦ eq_bot_iff.mpr <| by
      rintro _ ⟨p, rfl⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp p.2
      have hp_eq : p = ((1 : ℚ), (0 : ℚ)) • p := Subtype.ext <| by
        have hp2 : p.1.2 = 0 := by
          have := congrArg Prod.snd hc
          simpa using this
        ext <;> simp [hp2]
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (f p).2
      have hfp1 : (f p).1.1 = 0 := by
        have := congrArg Prod.fst hd
        simpa using this
      rw [Submodule.mem_bot, hp_eq, map_smul]
      ext
      · change (1 : ℚ) * (f p).1.1 = 0
        simp [hfp1]
      · change (0 : ℚ) * (f p).1.2 = 0
        simp
    simp only [hzero, iSup_bot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun z : N ↦ z.1.2) hmem)
  have hN_sig : InSigma (ℚ × ℚ) (ℚ × ℚ) N := (isSubfactor_submodule N).inSigma
  exact ⟨ℚ × ℚ, inferInstance, P, ℚ × ℚ, N, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hP_nt, inferInstance, hN_nt, hP_proj, hP_rel,
    (isSubfactor_submodule P).inSigma, hP_ck, hN_sig, hnot_gen,
    fun hg ↦ hnot_gen (hg.2 N hN_sig)⟩

end NonClosureAndProp26Counterexamples

end Papers.arxiv_2409_04059
