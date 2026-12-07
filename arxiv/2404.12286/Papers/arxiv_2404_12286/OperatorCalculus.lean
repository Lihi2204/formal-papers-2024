module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Basic
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Unbounded Operator Calculus and Conjugate-Operator Predicates

General unbounded-operator composition, commutators, reduced direct sums, series-defined functional
calculus (`e^A`, `log A`, `arctan A`, `Log(ω 1 - A)`), conjugate/time/ultra-weak time operators,
and weak Weyl relations for Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`).

## Main declarations

- `opComp`, `opComm`, `IsCCRDomain`, `IsSymmetricOp`, `IsBoundedOp`, `IsConjugateOperator`,
  `IsTimeOperator`, `opDirectSum`: composition, commutator, conjugate/time operators
  (Definition 1.1), and reduced direct sums (Definition 1.3) on `LinearPMap`.
- `opSeries`, `oneSubOp`, `opExp`, `opLog`, `opArctan`, `opArctanPaper`, `opLogShift`:
  series-defined operator functions $e^A$, $\log A$ (Definition 3.1), $\arctan A$ (standard series
  and the negated-sign variant of Definition 4.4), and $\mathrm{Log}(\omega \mathbf{1} - A)$
  (Definition 6.3).
- `UltraWeakTimeOperator`, `ObeysWeakWeylRelation`: ultra-weak time operators (Definition 4.6) and
  weak Weyl relations (Definition 7.1).

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`):
Definitions `\label{conj}`, 1.3, 2.1 (exponential series), `\label{def}`, 4.4, `\label{def-uwt}`,
`\label{DEF}`, and `\label{im1}`. Definition 4.4 (`CAOT2.tex` line 746) writes a leading minus
sign in the series for $\arctan(A)$; `opArctan` uses the standard series
$+\sum_{k=0}^\infty \frac{(-1)^k}{2k+1} A^{2k+1}$ matching Lemma 4.5 (`\label{uag}`), while
`opArctanPaper` preserves the literal negated formula for the counterexamples in
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Unbounded Operator Composition, Commutators, Conjugate & Time Operators -/

section GeneralOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The natural domain of the composition `A B` of two partial linear maps:
`D(AB) = {x ∈ D(B) | B x ∈ D(A)}`. -/
def opCompDomain (A B : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  Submodule.map B.domain.subtype (A.domain.comap B.toFun)

@[simp]
theorem mem_opCompDomain_iff {A B : H →ₗ.[ℂ] H} {x : H} :
    x ∈ opCompDomain A B ↔ ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ A.domain := by
  simp only [opCompDomain, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Subtype.exists]
  constructor
  · rintro ⟨a, ha, hBa, rfl⟩; exact ⟨ha, hBa⟩
  · rintro ⟨hx, hBx⟩; exact ⟨x, hx, hBx, rfl⟩

/-- Composition `A B` of two partial linear maps on its maximal domain
`D(AB) = {x ∈ D(B) | B x ∈ D(A)}`. -/
def opComp (A B : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain := opCompDomain A B
  toFun :=
    { toFun := fun x ↦
        let hx := mem_opCompDomain_iff.mp x.2
        A ⟨B ⟨x.1, hx.1⟩, hx.2⟩
      map_add' := fun x y ↦ by
        have hx := mem_opCompDomain_iff.mp x.2
        have hy := mem_opCompDomain_iff.mp y.2
        have hxy := mem_opCompDomain_iff.mp (x + y).2
        have hB : B ⟨(x + y : opCompDomain A B).1, hxy.1⟩ =
            B ⟨x.1, hx.1⟩ + B ⟨y.1, hy.1⟩ := B.map_add ⟨x.1, hx.1⟩ ⟨y.1, hy.1⟩
        rw [← A.map_add ⟨B ⟨x.1, hx.1⟩, hx.2⟩ ⟨B ⟨y.1, hy.1⟩, hy.2⟩]
        exact congrArg A (Subtype.ext hB)
      map_smul' := fun c x ↦ by
        have hx := mem_opCompDomain_iff.mp x.2
        have hcx := mem_opCompDomain_iff.mp (c • x).2
        have hB : B ⟨(c • x : opCompDomain A B).1, hcx.1⟩ = c • B ⟨x.1, hx.1⟩ :=
          B.map_smul c ⟨x.1, hx.1⟩
        rw [RingHom.id_apply, ← A.map_smul c ⟨B ⟨x.1, hx.1⟩, hx.2⟩]
        exact congrArg A (Subtype.ext hB) }

@[simp]
theorem opComp_domain (A B : H →ₗ.[ℂ] H) : (opComp A B).domain = opCompDomain A B :=
  rfl

theorem opComp_apply {A B : H →ₗ.[ℂ] H} {x : H} (hx : x ∈ B.domain) (hBx : B ⟨x, hx⟩ ∈ A.domain) :
    opComp A B ⟨x, mem_opCompDomain_iff.mpr ⟨hx, hBx⟩⟩ = A ⟨B ⟨x, hx⟩, hBx⟩ :=
  rfl

/-- The commutator `[A, B] = AB - BA` of two partial linear maps on `D(AB) ∩ D(BA)`. -/
def opComm (A B : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  opComp A B - opComp B A

@[simp]
theorem opComm_domain (A B : H →ₗ.[ℂ] H) :
    (opComm A B).domain = opCompDomain A B ⊓ opCompDomain B A :=
  rfl

theorem mem_opComm_domain_iff {A B : H →ₗ.[ℂ] H} {x : H} :
    x ∈ (opComm A B).domain ↔
      (∃ hxB : x ∈ B.domain, B ⟨x, hxB⟩ ∈ A.domain) ∧
      (∃ hxA : x ∈ A.domain, A ⟨x, hxA⟩ ∈ B.domain) := by
  simp [opComm_domain]

theorem opComm_apply {A B : H →ₗ.[ℂ] H} {x : H}
    (hxB : x ∈ B.domain) (hBx : B ⟨x, hxB⟩ ∈ A.domain)
    (hxA : x ∈ A.domain) (hAx : A ⟨x, hxA⟩ ∈ B.domain) :
    opComm A B ⟨x, mem_opComm_domain_iff.mpr ⟨⟨hxB, hBx⟩, ⟨hxA, hAx⟩⟩⟩ =
      A ⟨B ⟨x, hxB⟩, hBx⟩ - B ⟨A ⟨x, hxA⟩, hAx⟩ :=
  rfl

/-- A subspace `D` is a **CCR-domain** for `[A, B] = -i 1` if `D ≠ ⊥`,
`D ≤ D(AB) ∩ D(BA)`, and `[A, B] ψ = -i ψ` for all `ψ ∈ D`. -/
def IsCCRDomain (A B : H →ₗ.[ℂ] H) (D : Submodule ℂ H) : Prop :=
  D ≠ ⊥ ∧ ∃ hD : D ≤ (opComm A B).domain, ∀ ψ : D, opComm A B ⟨ψ.1, hD ψ.2⟩ = (-Complex.I) • ψ.1

theorem isCCRDomain_iff {A B : H →ₗ.[ℂ] H} {D : Submodule ℂ H} :
    IsCCRDomain A B D ↔
      D ≠ ⊥ ∧ ∃ hD : D ≤ (opComm A B).domain,
        ∀ ψ : D, opComm A B ⟨ψ.1, hD ψ.2⟩ = (-Complex.I) • ψ.1 :=
  Iff.rfl

/-- An operator `B` is symmetric on `H` if it is densely defined and formally self-adjoint. -/
def IsSymmetricOp (B : H →ₗ.[ℂ] H) : Prop :=
  Dense (B.domain : Set H) ∧ B.IsFormalAdjoint B

@[simp]
theorem isSymmetricOp_iff {B : H →ₗ.[ℂ] H} :
    IsSymmetricOp B ↔ Dense (B.domain : Set H) ∧ B.IsFormalAdjoint B :=
  Iff.rfl

/-- An operator `B` is bounded on its domain if there exists `C ≥ 0` such that
`‖B x‖ ≤ C * ‖x‖` for all `x ∈ D(B)`. -/
def IsBoundedOp (B : H →ₗ.[ℂ] H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : B.domain, ‖B x‖ ≤ C * ‖(x : H)‖

theorem isBoundedOp_iff {B : H →ₗ.[ℂ] H} :
    IsBoundedOp B ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : B.domain, ‖B x‖ ≤ C * ‖(x : H)‖ :=
  Iff.rfl

/-- Definition 1.1 (`\label{conj}`): Given a self-adjoint operator `A` on a complete Hilbert space
`H`, `B` is a **conjugate operator** of `A` if there exists a nonzero CCR-domain `D` for
`[A, B] = -i 1`. -/
def IsConjugateOperator [CompleteSpace H] (A B : H →ₗ.[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧ ∃ D : Submodule ℂ H, IsCCRDomain A B D

/-- Definition 1.1 (`\label{conj}`): A symmetric conjugate operator of a self-adjoint operator `A`
is called a **time operator** of `A`. -/
def IsTimeOperator [CompleteSpace H] (A B : H →ₗ.[ℂ] H) : Prop :=
  IsConjugateOperator A B ∧ IsSymmetricOp B

theorem isConjugateOperator_iff [CompleteSpace H] {A B : H →ₗ.[ℂ] H} :
    IsConjugateOperator A B ↔ IsSelfAdjoint A ∧ ∃ D : Submodule ℂ H, IsCCRDomain A B D :=
  Iff.rfl

theorem isTimeOperator_iff [CompleteSpace H] {A B : H →ₗ.[ℂ] H} :
    IsTimeOperator A B ↔ IsConjugateOperator A B ∧ IsSymmetricOp B :=
  Iff.rfl

/-- Helper linear equivalence `A.domain × B.domain ≃ₗ[ℂ] (A.domain ⊔ B.domain)` for disjoint
domains. -/
def directSumDomainEquiv (A B : H →ₗ.[ℂ] H)
    (hdisj : Disjoint A.domain.topologicalClosure B.domain.topologicalClosure) :
    (A.domain × B.domain) ≃ₗ[ℂ] (A.domain ⊔ B.domain : Submodule ℂ H) :=
  let hAB : Disjoint A.domain B.domain :=
    hdisj.mono A.domain.le_topologicalClosure B.domain.le_topologicalClosure
  LinearEquiv.ofBijective
    ((Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right))
    ⟨by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hval : (a₁ : H) + b₁ = (a₂ : H) + b₂ := congrArg Subtype.val h
      have hsub : (a₁ : H) - a₂ = (b₂ : H) - b₁ := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (b₂ : H)]
        exact hval
      have ha : (a₁ : H) - a₂ ∈ A.domain := A.domain.sub_mem a₁.2 a₂.2
      have hb : (a₁ : H) - a₂ ∈ B.domain := hsub ▸ B.domain.sub_mem b₂.2 b₁.2
      have h0 : (a₁ : H) - a₂ = 0 := Submodule.disjoint_def.mp hAB _ ha hb
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm),
     by
      rintro ⟨z, hz⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩

/-- Definition 1.3: Direct sum `A ⊕ B` of two partial linear maps `A, B` on `H` whose domain
closures are disjoint (`A.domain.topologicalClosure ⊓ B.domain.topologicalClosure = ⊥`). -/
def opDirectSum (A B : H →ₗ.[ℂ] H)
    (hdisj : Disjoint A.domain.topologicalClosure B.domain.topologicalClosure) :
    H →ₗ.[ℂ] H where
  domain := A.domain ⊔ B.domain
  toFun := (A.toFun.coprod B.toFun).comp (directSumDomainEquiv A B hdisj).symm.toLinearMap

@[simp]
theorem opDirectSum_domain (A B : H →ₗ.[ℂ] H)
    (hdisj : Disjoint A.domain.topologicalClosure B.domain.topologicalClosure) :
    (opDirectSum A B hdisj).domain = A.domain ⊔ B.domain :=
  rfl

theorem opDirectSum_apply_add (A B : H →ₗ.[ℂ] H)
    (hdisj : Disjoint A.domain.topologicalClosure B.domain.topologicalClosure)
    (a : A.domain) (b : B.domain) :
    opDirectSum A B hdisj ⟨(a : H) + b, Submodule.add_mem_sup a.2 b.2⟩ = A a + B b := by
  change (A.toFun.coprod B.toFun)
    ((directSumDomainEquiv A B hdisj).symm ⟨(a : H) + b, Submodule.add_mem_sup a.2 b.2⟩) = _
  have he : directSumDomainEquiv A B hdisj (a, b) = ⟨(a : H) + b, Submodule.add_mem_sup a.2 b.2⟩ :=
    rfl
  rw [← he, (directSumDomainEquiv A B hdisj).symm_apply_apply]
  rfl

/-! ### 2. Series-Defined Operator Functions (`e^A`, `log A`, `arctan A`, `Log(ω - A)`) -/

/-- Domain of the strong operator series `∑_{k=0}^∞ T k`: vectors belonging to `⋂_k D(T k)` for
which the partial sums `∑_{k < K} T k f` converge in `H`. -/
def opSeriesDomain (T : ℕ → H →ₗ.[ℂ] H) : Submodule ℂ H where
  carrier := {f : H | ∃ hdom : ∀ k : ℕ, f ∈ (T k).domain,
    ∃ L : H, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, T k ⟨f, hdom k⟩) atTop (𝓝 L)}
  zero_mem' := by
    refine ⟨fun k ↦ (T k).domain.zero_mem, 0, ?_⟩
    have h0 : ∀ K : ℕ, ∑ k ∈ Finset.range K, T k ⟨0, (T k).domain.zero_mem⟩ = 0 :=
      fun K ↦ Finset.sum_eq_zero fun k _ ↦ (T k).map_zero
    simp_rw [h0]
    exact tendsto_const_nhds
  add_mem' := by
    rintro f g ⟨hf, Lf, hLf⟩ ⟨hg, Lg, hLg⟩
    refine ⟨fun k ↦ (T k).domain.add_mem (hf k) (hg k), Lf + Lg, ?_⟩
    have hsum : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, T k ⟨f + g, (T k).domain.add_mem (hf k) (hg k)⟩) =
        (∑ k ∈ Finset.range K, T k ⟨f, hf k⟩) + (∑ k ∈ Finset.range K, T k ⟨g, hg k⟩) := by
      intro K
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (T k).map_add ⟨f, hf k⟩ ⟨g, hg k⟩
    simp_rw [hsum]
    exact hLf.add hLg
  smul_mem' := by
    rintro c f ⟨hf, Lf, hLf⟩
    refine ⟨fun k ↦ (T k).domain.smul_mem c (hf k), c • Lf, ?_⟩
    have hsum : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, T k ⟨c • f, (T k).domain.smul_mem c (hf k)⟩) =
        c • (∑ k ∈ Finset.range K, T k ⟨f, hf k⟩) := by
      intro K
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (T k).map_smul c ⟨f, hf k⟩
    simp_rw [hsum]
    exact hLf.const_smul c

@[simp]
theorem mem_opSeriesDomain_iff {T : ℕ → H →ₗ.[ℂ] H} {f : H} :
    f ∈ opSeriesDomain T ↔
      ∃ hdom : ∀ k : ℕ, f ∈ (T k).domain,
        ∃ L : H, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, T k ⟨f, hdom k⟩) atTop (𝓝 L) :=
  Iff.rfl

/-- Strong operator series `∑_{k=0}^∞ T k` as a partial linear map on `opSeriesDomain T`. -/
def opSeries (T : ℕ → H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain := opSeriesDomain T
  toFun :=
    { toFun := fun f ↦
        let hdom := (mem_opSeriesDomain_iff.mp f.2).choose
        limUnder atTop (fun K : ℕ ↦ ∑ k ∈ Finset.range K, T k ⟨f.1, hdom k⟩)
      map_add' := fun f g ↦ by
        obtain ⟨hf, Lf, hLf⟩ := mem_opSeriesDomain_iff.mp f.2
        obtain ⟨hg, Lg, hLg⟩ := mem_opSeriesDomain_iff.mp g.2
        have hsum : ∀ K : ℕ,
            (∑ k ∈ Finset.range K, T k ⟨(f + g : opSeriesDomain T).1,
              (mem_opSeriesDomain_iff.mp (f + g).2).choose k⟩) =
            (∑ k ∈ Finset.range K, T k ⟨f.1, hf k⟩) +
            (∑ k ∈ Finset.range K, T k ⟨g.1, hg k⟩) := by
          intro K
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (T k).map_add ⟨f.1, hf k⟩ ⟨g.1, hg k⟩
        have hfg : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, T k ⟨(f + g : opSeriesDomain T).1,
            (mem_opSeriesDomain_iff.mp (f + g).2).choose k⟩) atTop (𝓝 (Lf + Lg)) := by
          simp_rw [hsum]; exact hLf.add hLg
        rw [hfg.limUnder_eq, hLf.limUnder_eq, hLg.limUnder_eq]
      map_smul' := fun c f ↦ by
        obtain ⟨hf, Lf, hLf⟩ := mem_opSeriesDomain_iff.mp f.2
        have hsum : ∀ K : ℕ,
            (∑ k ∈ Finset.range K, T k ⟨(c • f : opSeriesDomain T).1,
              (mem_opSeriesDomain_iff.mp (c • f).2).choose k⟩) =
            c • (∑ k ∈ Finset.range K, T k ⟨f.1, hf k⟩) := by
          intro K
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (T k).map_smul c ⟨f.1, hf k⟩
        have hcf : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, T k ⟨(c • f : opSeriesDomain T).1,
            (mem_opSeriesDomain_iff.mp (c • f).2).choose k⟩) atTop (𝓝 (c • Lf)) := by
          simp_rw [hsum]; exact hLf.const_smul c
        rw [hcf.limUnder_eq, hLf.limUnder_eq, RingHom.id_apply] }

@[simp]
theorem opSeries_domain (T : ℕ → H →ₗ.[ℂ] H) : (opSeries T).domain = opSeriesDomain T :=
  rfl

theorem opSeries_apply_eq {T : ℕ → H →ₗ.[ℂ] H} {f L : H}
    (hdom : ∀ k : ℕ, f ∈ (T k).domain)
    (hL : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, T k ⟨f, hdom k⟩) atTop (𝓝 L)) :
    opSeries T ⟨f, ⟨hdom, L, hL⟩⟩ = L :=
  hL.limUnder_eq

/-- The shifted operator `1 - A` as a partial linear map on `D(A)`. -/
def oneSubOp (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ - A

@[simp]
theorem oneSubOp_domain (A : H →ₗ.[ℂ] H) : (oneSubOp A).domain = A.domain := by
  change (⊤ : Submodule ℂ H) ⊓ A.domain = A.domain
  exact top_inf_eq A.domain

theorem oneSubOp_apply (A : H →ₗ.[ℂ] H) (x : A.domain) :
    oneSubOp A ⟨x.1, by simp [x.2]⟩ = (x : H) - A x :=
  rfl

/-- The exponential operator `e^A f = ∑_{k=0}^∞ (k!)⁻¹ A^k f` (Section 2.1). -/
def opExp (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  opSeries (fun k ↦ ((k.factorial : ℂ)⁻¹) • A.pow k)

/-- Definition 3.1 (`\label{def}`): The operator logarithm
`log A f = -∑_{k=1}^∞ k⁻¹ (1 - A)^k f`. -/
def opLog (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  opSeries (fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1))

/-- Standard operator arctangent `arctan(A) φ = +∑_{k=0}^∞ ((-1)^k / (2k + 1)) A^{2k+1} φ`. -/
def opArctan (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  opSeries (fun k ↦ (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ))) • A.pow (2 * k + 1))

/-- Negated-sign series literally written in Definition 4.4 of `arXiv:2404.12286v3`:
`opArctanPaper A = -opArctan A`. -/
def opArctanPaper (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  -opArctan A

/-- Definition 6.3 (`\label{DEF}`): The shifted logarithm
`Log(ω 1 - A) φ = (log ω) φ - ∑_{k=1}^∞ k⁻¹ (ω⁻¹ A)^k φ`. -/
def opLogShift (ω : ℂ) (A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  (Complex.log ω • (LinearMap.id : H →ₗ[ℂ] H)) +ᵥ opLog (oneSubOp (ω⁻¹ • A))

@[simp]
theorem opLogShift_domain (ω : ℂ) (A : H →ₗ.[ℂ] H) :
    (opLogShift ω A).domain = (opLog (oneSubOp (ω⁻¹ • A))).domain :=
  rfl

theorem opLogShift_apply (ω : ℂ) (A : H →ₗ.[ℂ] H) (x : (opLogShift ω A).domain) :
    opLogShift ω A x = Complex.log ω • (x : H) + opLog (oneSubOp (ω⁻¹ • A)) x := by
  have h := LinearPMap.vadd_apply (f := Complex.log ω • (LinearMap.id : H →ₗ[ℂ] H))
    (g := opLog (oneSubOp (ω⁻¹ • A))) x
  simpa [opLogShift, add_comm] using h

/-! ### 3. Ultra-Weak Time Operators & Weak Weyl Relations -/

section CompleteOperators

variable [CompleteSpace H]

/-- Definition 4.6 (`\label{def-uwt}`): An **ultra-weak time operator** of a self-adjoint operator
`H_op` on `H` is a sesquilinear form `T : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ` (antilinear in the first slot,
linear in the second) together with nonzero subspaces `D, E ≤ D₁ ⊓ D₂` satisfying:
(1) `E ≤ D(H_op) ⊓ D`;
(2) `conj (T φ ψ) = T ψ φ` for all `φ, ψ ∈ D`;
(3) `H_op E ≤ D₁` and `T (H_op φ) ψ - conj (T (H_op ψ) φ) = -i ⟪φ, ψ⟫` for all `φ, ψ ∈ E`. -/
structure UltraWeakTimeOperator (H_op : H →ₗ.[ℂ] H) (D₁ D₂ : Submodule ℂ H)
    (T : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ) : Prop where
  /-- `H_op` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint H_op
  /-- `D₁` and `D₂` are nonzero subspaces. -/
  D₁_ne_bot : D₁ ≠ ⊥
  D₂_ne_bot : D₂ ≠ ⊥
  /-- Existence of symmetric domain `D` and ultra-weak CCR-domain `E`. -/
  exists_domains : ∃ D E : Submodule ℂ H,
    D ≠ ⊥ ∧ E ≠ ⊥ ∧
    ∃ (hD₁ : D ≤ D₁) (hD₂ : D ≤ D₂) (hEH : E ≤ H_op.domain) (hED : E ≤ D),
      (∀ φ ψ : D, conj (T ⟨φ.1, hD₁ φ.2⟩ ⟨ψ.1, hD₂ ψ.2⟩) = T ⟨ψ.1, hD₁ ψ.2⟩ ⟨φ.1, hD₂ φ.2⟩) ∧
      ∃ (hHE : ∀ φ : E, H_op ⟨φ.1, hEH φ.2⟩ ∈ D₁),
        ∀ φ ψ : E,
          T ⟨H_op ⟨φ.1, hEH φ.2⟩, hHE φ⟩ ⟨ψ.1, hD₂ (hED ψ.2)⟩ -
            conj (T ⟨H_op ⟨ψ.1, hEH ψ.2⟩, hHE ψ⟩ ⟨φ.1, hD₂ (hED φ.2)⟩) =
          (-Complex.I) * ⟪(φ : H), (ψ : H)⟫_ℂ

/-- Explicit-domain refinement of `UltraWeakTimeOperator` (Definition 4.6, `\label{def-uwt}`),
certifying that the named subspaces `D` and `E` themselves serve as the symmetric domain and
ultra-weak CCR-domain of `T` with respect to `H_op`. -/
structure UltraWeakTimeOperatorOn (H_op : H →ₗ.[ℂ] H) (D₁ D₂ : Submodule ℂ H)
    (T : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ) (D E : Submodule ℂ H) : Prop where
  /-- `H_op` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint H_op
  /-- `D₁`, `D₂`, `D`, `E` are nonzero subspaces. -/
  D₁_ne_bot : D₁ ≠ ⊥
  D₂_ne_bot : D₂ ≠ ⊥
  D_ne_bot : D ≠ ⊥
  E_ne_bot : E ≠ ⊥
  /-- Domain inclusions `E ≤ D ≤ D₁ ⊓ D₂` and `E ≤ D(H_op)`. -/
  D_le_D₁ : D ≤ D₁
  D_le_D₂ : D ≤ D₂
  E_le_dom : E ≤ H_op.domain
  E_le_D : E ≤ D
  /-- Symmetry of `T` on `D`. -/
  symm : ∀ φ ψ : D,
    conj (T ⟨φ.1, D_le_D₁ φ.2⟩ ⟨ψ.1, D_le_D₂ ψ.2⟩) = T ⟨ψ.1, D_le_D₁ ψ.2⟩ ⟨φ.1, D_le_D₂ φ.2⟩
  /-- `H_op` maps `E` into `D₁`. -/
  mapsTo_D₁ : ∀ φ : E, H_op ⟨φ.1, E_le_dom φ.2⟩ ∈ D₁
  /-- Ultra-weak CCR on `E`. -/
  ccr : ∀ φ ψ : E,
    T ⟨H_op ⟨φ.1, E_le_dom φ.2⟩, mapsTo_D₁ φ⟩ ⟨ψ.1, D_le_D₂ (E_le_D ψ.2)⟩ -
      conj (T ⟨H_op ⟨ψ.1, E_le_dom ψ.2⟩, mapsTo_D₁ ψ⟩ ⟨φ.1, D_le_D₂ (E_le_D φ.2)⟩) =
    (-Complex.I) * ⟪(φ : H), (ψ : H)⟫_ℂ

/-- Every explicit-domain ultra-weak time operator is an `UltraWeakTimeOperator`. -/
theorem UltraWeakTimeOperatorOn.toUltraWeakTimeOperator {H_op : H →ₗ.[ℂ] H}
    {D₁ D₂ D E : Submodule ℂ H} {T : D₁ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ}
    (h : UltraWeakTimeOperatorOn H_op D₁ D₂ T D E) :
    UltraWeakTimeOperator H_op D₁ D₂ T :=
  ⟨h.isSelfAdjoint, h.D₁_ne_bot, h.D₂_ne_bot, D, E, h.D_ne_bot, h.E_ne_bot,
    h.D_le_D₁, h.D_le_D₂, h.E_le_dom, h.E_le_D, h.symm, h.mapsTo_D₁, h.ccr⟩

/-- Definition 7.1 (`\label{im1}`): A pair `(H_op, A)` of a self-adjoint operator `H_op` and a
symmetric operator `A` on `H` **obeys the weak Weyl relation** if for all `t : ℝ`,
`e^{-i t H_op} D(A) ⊆ D(A)` and `A e^{-i t H_op} φ = e^{-i t H_op} (A φ + t φ)` for `φ ∈ D(A)`. -/
def ObeysWeakWeylRelation (H_op A : H →ₗ.[ℂ] H) : Prop :=
  ∃ (hH : IsSelfAdjoint H_op), IsSymmetricOp A ∧
    let U := TauCeti.ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH)
    ∀ t : ℝ, ∃ hdom : ∀ φ : A.domain, U (-t) (φ : H) ∈ A.domain,
      ∀ φ : A.domain,
        A ⟨U (-t) (φ : H), hdom φ⟩ = U (-t) (A φ + (t : ℂ) • (φ : H))

end CompleteOperators

end GeneralOperators

end Papers.arxiv_2404_12286

end
