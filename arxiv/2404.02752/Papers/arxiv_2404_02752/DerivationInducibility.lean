module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.NonAbelianExtension
public import Papers.arxiv_2404_02752.DerivationAction

/-!
# Inducibility of Pairs of Derivations and Wells Exact Sequences

This module formalizes Section 6 of `arXiv:2404.02752` (`Ws.tex:1388-1660`) under standard Lean
axioms only: the Lie subalgebra `Der_B(E)` of relative Rota–Baxter derivations preserving `B`
and `M` (`derSub`), the induced Lie homomorphism `digamma : Der_B(E) →ₗ⁅R⁆ g(A, B)`
(`derInduceHom`), the derivation Wells map `W : g(A, B) →ₗ[R] H²(A, B)` (`derivWellsMap`),
Theorem `We` characterizing inducible derivation pairs by `W(d_A, d_B) = 0`
(`isDerivInducible_iff_wells_eq_zero`), Proposition `Cb` identifying `Ker digamma ≃ Z¹(A, B)`
(`kerDerInduceEquivOneCocycle`, `oneCocycleToDerSub`) and `Im digamma = Ker W`
(`derInduceHom_range_eq_ker_derivWellsMap`), and the derivation Wells exact sequence
`0 → Z¹(A, B) → Der_B(E) → g(A, B) → H²(A, B)` (`deriv_wells_exact_seq`) over arbitrary
commutative rings with a section, together with projective and field corollaries.

## Main declarations

* `Papers.arxiv_2404_02752.derSub`, `mem_derSub_iff`: Lie subalgebra `Der_B(E)` of derivations
  preserving `B` and `M`.
* `Papers.arxiv_2404_02752.derInduceHom`, `IsDerivInducible`, `IsDerivPairInducible`:
  restriction/projection Lie homomorphism `digamma : Der_B(E) →ₗ⁅R⁆ g(A, B)` and inducibility
  predicates.
* `Papers.arxiv_2404_02752.derivWellsMap`, `derivWellsMap_eq_of_section`: the Wells map
  `W : g(A, B) →ₗ[R] H²(A, B)` and its independence of section choice.
* `Papers.arxiv_2404_02752.isDerivInducible_iff_wells_eq_zero`, `isDerivPairInducible_iff`:
  Theorem `We` characterizing inducible derivation pairs by vanishing of the Wells map.
* `Papers.arxiv_2404_02752.kerDerInduceEquivOneCocycle`, `oneCocycleToDerSub`: Proposition
  `Cb (i)` identifying `Ker digamma` with `1`-cocycles `Z¹(A, B)`.
* `Papers.arxiv_2404_02752.derInduceHom_range_eq_ker_derivWellsMap`, `deriv_wells_exact_seq`:
  Proposition `Cb (iii)` and the Wells exact sequence for derivations of an abelian extension.

## Source correspondence

In `Ws.tex`:
* `Ws.tex:1395-1400` (`Wm`): `derivWellsMap`, `derivWellsMap_eq_of_section`.
* `Ws.tex:1404-1433` (`Dk`): `derSub`, `derInduceHom`, `IsDerivInducible`,
  `IsDerivPairInducible`.
* `Ws.tex:1437-1550` (`Thm We`, `Mp1`–`Mp7`, `Wc1`–`Wc3`):
  `isDerivInducible_iff_wells_eq_zero`, `isDerivPairInducible_iff`.
* `Ws.tex:1552-1648` (`Prop Cb`, `Dr1`, `Der2`–`Der3`): `kerDerInduceEquivOneCocycle`,
  `oneCocycleToDerSub`, `derInduceHom_range_eq_ker_derivWellsMap`.
* `Ws.tex:1650-1660`: `deriv_wells_exact_seq`, `deriv_wells_exact_seq_of_projective`,
  `deriv_wells_exact_seq_of_field`.

## Formalization Notes

* `Ws.tex:1404-1405` (`Der_B(E)`): the paper writes `d_{\hat V}(M) = M` alongside
  `d_{\hat A}(B) ⊆ B`. Over any module `M ≠ 0`, surjectivity on `M` fails for the zero
  derivation and is not closed under addition, scalar multiplication, or Lie brackets. We define
  `derSub E` using forward invariance `d_{\hat V}(M) ⊆ M`, matching `d_{\hat A}(B) ⊆ B` and
  forming a genuine Lie subalgebra `Der_B(E) ≤ Der(E)`.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section DerSub

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The Lie subalgebra `Der_B(E)` of derivations of `E` preserving the ideal `B` (`d_A(B) ⊆ B`)
and submodule `M` (`d_V(M) ⊆ M`). -/
def derSub (E : NonAbelianExtension T S) :
    LieSubalgebra R (LieAlgebra.RelRotaBaxter.Derivation E.op) where
  carrier :=
    { d | (∀ a : B, ∃ b : B, d.toLieDerivation (E.inclA a) = E.inclA b) ∧
          (∀ m : M, ∃ n : M, d.toLinearMap (E.inclV m) = E.inclV n) }
  zero_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩
  add_mem' {d₁ d₂} h₁ h₂ :=
    ⟨fun a ↦ let ⟨b₁, hb₁⟩ := h₁.1 a; let ⟨b₂, hb₂⟩ := h₂.1 a
      ⟨b₁ + b₂, by simp [hb₁, hb₂]⟩,
     fun m ↦ let ⟨n₁, hn₁⟩ := h₁.2 m; let ⟨n₂, hn₂⟩ := h₂.2 m
      ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩⟩
  smul_mem' c {d} hd :=
    ⟨fun a ↦ let ⟨b, hb⟩ := hd.1 a; ⟨c • b, by simp [hb]⟩,
     fun m ↦ let ⟨n, hn⟩ := hd.2 m; ⟨c • n, by simp [hn]⟩⟩
  lie_mem' {d₁ d₂} h₁ h₂ :=
    ⟨fun a ↦
      let ⟨b₂, hb₂⟩ := h₂.1 a; let ⟨b₁₂, hb₁₂⟩ := h₁.1 b₂
      let ⟨b₁, hb₁⟩ := h₁.1 a; let ⟨b₂₁, hb₂₁⟩ := h₂.1 b₁
      ⟨b₁₂ - b₂₁, by
        simp only [LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation,
          LieDerivation.lie_apply, hb₂, hb₁₂, hb₁, hb₂₁, map_sub]⟩,
     fun m ↦
      let ⟨n₂, hn₂⟩ := h₂.2 m; let ⟨n₁₂, hn₁₂⟩ := h₁.2 n₂
      let ⟨n₁, hn₁⟩ := h₁.2 m; let ⟨n₂₁, hn₂₁⟩ := h₂.2 n₁
      ⟨n₁₂ - n₂₁, by
        simp only [LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, Ring.lie_def,
          LinearMap.sub_apply, mul_apply_eq_comp, hn₂, hn₁₂, hn₁, hn₂₁, map_sub]⟩⟩

/-- Membership characterization for `derSub E`. -/
theorem mem_derSub_iff (E : NonAbelianExtension T S)
    (d : LieAlgebra.RelRotaBaxter.Derivation E.op) :
    d ∈ derSub E ↔
      (∀ a : B, ∃ b : B, d.toLieDerivation (E.inclA a) = E.inclA b) ∧
      (∀ m : M, ∃ n : M, d.toLinearMap (E.inclV m) = E.inclV n) :=
  Iff.rfl

private lemma derSub_mem_kerA (E : NonAbelianExtension T S)
    {d : LieAlgebra.RelRotaBaxter.Derivation E.op} (hd : d ∈ derSub E) (a : B) :
    d.toLieDerivation (E.inclA a) ∈ E.projA.ker := by
  obtain ⟨b, hb⟩ := hd.1 a
  rw [hb]
  exact E.inclA_mem_ker_projA b

private lemma derSub_mem_kerV (E : NonAbelianExtension T S)
    {d : LieAlgebra.RelRotaBaxter.Derivation E.op} (hd : d ∈ derSub E) (m : M) :
    d.toLinearMap (E.inclV m) ∈ LinearMap.ker E.projV := by
  obtain ⟨n, hn⟩ := hd.2 m
  rw [hn]
  exact E.inclV_mem_ker_projV n

private lemma derSub_projA_eq_of_projA_eq (E : NonAbelianExtension T S)
    {d : LieAlgebra.RelRotaBaxter.Derivation E.op} (hd : d ∈ derSub E) {x₁ x₂ : E.EAlg}
    (hx : E.projA x₁ = E.projA x₂) :
    E.projA (d.toLieDerivation x₁) = E.projA (d.toLieDerivation x₂) := by
  have hker : x₁ - x₂ ∈ E.projA.ker := LieHom.mem_ker.mpr (by rw [map_sub, hx, sub_self])
  obtain ⟨a, ha⟩ := E.mem_ker_projA_iff.mp hker
  obtain ⟨b, hb⟩ := hd.1 a
  have hsub : d.toLieDerivation x₁ - d.toLieDerivation x₂ = E.inclA b := by
    rw [← map_sub, ← ha, hb]
  exact sub_eq_zero.mp (by rw [← map_sub, hsub, E.projA_inclA])

private lemma derSub_projV_eq_of_projV_eq (E : NonAbelianExtension T S)
    {d : LieAlgebra.RelRotaBaxter.Derivation E.op} (hd : d ∈ derSub E) {v₁ v₂ : E.EMod}
    (hv : E.projV v₁ = E.projV v₂) :
    E.projV (d.toLinearMap v₁) = E.projV (d.toLinearMap v₂) := by
  have hker : v₁ - v₂ ∈ LinearMap.ker E.projV :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hv, sub_self])
  obtain ⟨m, hm⟩ := E.mem_ker_projV_iff.mp hker
  obtain ⟨n, hn⟩ := hd.2 m
  have hsub : d.toLinearMap v₁ - d.toLinearMap v₂ = E.inclV n := by
    rw [← map_sub, ← hm, hn]
  exact sub_eq_zero.mp (by rw [← map_sub, hsub, E.projV_inclV])

private noncomputable def derBar (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) : LieAlgebra.RelRotaBaxter.Derivation T where
  toLieDerivation :=
    { toLinearMap := E.projA.toLinearMap.comp (d.1.toLieDerivation.toLinearMap.comp sec.secA)
      leibniz' := fun x y ↦ by
        simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieDerivation.coeFn_coe]
        rw [derSub_projA_eq_of_projA_eq E d.2 (x₁ := sec.secA ⁅x, y⁆)
          (x₂ := ⁅sec.secA x, sec.secA y⁆) (by simp)]
        rw [d.1.toLieDerivation.apply_lie_eq_sub, map_sub, LieHom.map_lie, LieHom.map_lie,
          sec.projA_secA, sec.projA_secA] }
  toLinearMap := E.projV.comp (d.1.toLinearMap.comp sec.secV)
  map_op' v := by
    simp only [LinearMap.comp_apply, LieDerivation.mk_coe, LieHom.coe_toLinearMap,
      LieDerivation.coeFn_coe]
    rw [← E.projA_op, d.1.map_op]
    exact derSub_projA_eq_of_projA_eq E d.2 (by simp)
  map_lie_mod' x v := by
    simp only [LinearMap.comp_apply, LieDerivation.mk_coe, LieHom.coe_toLinearMap,
      LieDerivation.coeFn_coe]
    rw [derSub_projV_eq_of_projV_eq E d.2 (v₁ := sec.secV ⁅x, v⁆)
      (v₂ := ⁅sec.secA x, sec.secV v⁆) (by simp)]
    rw [d.1.map_lie_mod, map_add, E.projV_bracket, E.projV_bracket, sec.projA_secA,
      sec.projV_secV]

private noncomputable def derRestrB (E : NonAbelianExtension T S) (d : derSub E) :
    Module.End R B where
  toFun a := E.toKerA.symm ⟨d.1.toLieDerivation (E.inclA a), derSub_mem_kerA E d.2 a⟩
  map_add' _ _ := E.inclA_injective <| by
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_add]
  map_smul' _ _ := E.inclA_injective <| by
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, RingHom.id_apply]

private lemma inclA_derRestrB (E : NonAbelianExtension T S) (d : derSub E) (a : B) :
    E.inclA (derRestrB E d a) = d.1.toLieDerivation (E.inclA a) :=
  E.inclA_toKerA_symm _

private noncomputable def derRestrM (E : NonAbelianExtension T S) (d : derSub E) :
    Module.End R M where
  toFun m := E.toKerV.symm ⟨d.1.toLinearMap (E.inclV m), derSub_mem_kerV E d.2 m⟩
  map_add' _ _ := E.inclV_injective <| by
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_add]
  map_smul' _ _ := E.inclV_injective <| by
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, RingHom.id_apply]

private lemma inclV_derRestrM (E : NonAbelianExtension T S) (d : derSub E) (m : M) :
    E.inclV (derRestrM E d m) = d.1.toLinearMap (E.inclV m) :=
  E.inclV_toKerV_symm _

/-- Section-free inducibility predicate on triples `(dA, dB, dM) ∈ Der(A) × End(B) × End(M)`. -/
def IsDerivPairInducible (E : NonAbelianExtension T S)
    (dA : LieAlgebra.RelRotaBaxter.Derivation T) (dB : Module.End R B) (dM : Module.End R M) :
    Prop :=
  ∃ d : derSub E,
    (∀ x : E.EAlg, dA.toLieDerivation (E.projA x) = E.projA (d.1.toLieDerivation x)) ∧
    (∀ v : E.EMod, dA.toLinearMap (E.projV v) = E.projV (d.1.toLinearMap v)) ∧
    (∀ a : B, d.1.toLieDerivation (E.inclA a) = E.inclA (dB a)) ∧
    (∀ m : M, d.1.toLinearMap (E.inclV m) = E.inclV (dM m))

/-- Defining equivalence for `IsDerivPairInducible`. -/
theorem isDerivPairInducible_def (E : NonAbelianExtension T S)
    (dA : LieAlgebra.RelRotaBaxter.Derivation T) (dB : Module.End R B) (dM : Module.End R M) :
    IsDerivPairInducible E dA dB dM ↔
      ∃ d : derSub E,
        (∀ x : E.EAlg, dA.toLieDerivation (E.projA x) = E.projA (d.1.toLieDerivation x)) ∧
        (∀ v : E.EMod, dA.toLinearMap (E.projV v) = E.projV (d.1.toLinearMap v)) ∧
        (∀ a : B, d.1.toLieDerivation (E.inclA a) = E.inclA (dB a)) ∧
        (∀ m : M, d.1.toLinearMap (E.inclV m) = E.inclV (dM m)) :=
  Iff.rfl

end DerSub

section AbelianDerivInducibility

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieModule R A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [IsLieAbelian B] [LieModule.IsTrivial B M]

omit [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [LieModule.IsTrivial B M] in
private lemma bracket_inclA_inclA_eq_zero (E : NonAbelianExtension T S) (a b : B) :
    ⁅E.inclA a, E.inclA b⁆ = 0 := by
  rw [← LieHom.map_lie, trivial_lie_zero, map_zero]

omit [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [IsLieAbelian B] in
private lemma bracket_inclA_inclV_eq_zero (E : NonAbelianExtension T S) (a : B) (m : M) :
    ⁅E.inclA a, E.inclV m⁆ = 0 := by
  rw [← E.inclV_bracket_inclA_inclV, trivial_lie_zero, map_zero]

/-- The representation `(cocycleOfSection E sec).toRep` induced by an abelian extension `E` does
not depend on the choice of section `sec`. -/
theorem cocycleOfSection_toRep_eq_of_section (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) :
    (cocycleOfSection E sec₁).toRep = (cocycleOfSection E sec₂).toRep := by
  have heq := (NonAbelianTwoCocycle.equiv_def _ _).mp (cocycleOfSection_equiv E sec₁ sec₂)
  rcases heq with ⟨ζ, η, h⟩
  rcases (NonAbelianTwoCocycle.isEquivBy_def _ _ _ _).mp h with ⟨_, h2, h3, h4, _, _⟩
  refine Rep.ext (LieHom.ext fun x ↦ LinearMap.ext fun b ↦ ?_)
    (LieHom.ext fun x ↦ LinearMap.ext fun m ↦ ?_)
    (LinearMap.ext fun v ↦ LinearMap.ext fun b ↦ ?_)
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h2 x b)
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h3 x m)
  · exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h4 v b)

/-- Compatibility `IsCompatibleDerivPair` for `(cocycleOfSection E sec).toRep` is independent of
the section `sec`. -/
theorem isCompatibleDerivPair_congr_section (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : Module.End R B) (dM : Module.End R M) :
    IsCompatibleDerivPair (cocycleOfSection E sec₁).toRep dA dB dM ↔
      IsCompatibleDerivPair (cocycleOfSection E sec₂).toRep dA dB dM := by
  rw [cocycleOfSection_toRep_eq_of_section E sec₁ sec₂]

private lemma derBar_bd1 (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (x : A) (m : M) :
    derRestrM E d ((cocycleOfSection E sec).toRep.rhoM x m) =
      (cocycleOfSection E sec).toRep.rhoM x (derRestrM E d m) +
        (cocycleOfSection E sec).toRep.rhoM ((derBar E sec d).toLieDerivation x) m := by
  apply E.inclV_injective
  simp only [NonAbelianTwoCocycle.toRep_rhoM, map_add, inclV_derRestrM,
    inclV_cocycleOfSection_rhoM, d.1.map_lie_mod]
  have hdx := (sec.inclA_coordB_add_secA (d.1.toLieDerivation (sec.secA x))).symm
  have hproj : E.projA (d.1.toLieDerivation (sec.secA x)) =
      (derBar E sec d).toLieDerivation x := rfl
  rw [hdx, hproj, add_lie, bracket_inclA_inclV_eq_zero, zero_add]

private lemma derBar_bd2 (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (x : A) (a : B) :
    derRestrB E d ((cocycleOfSection E sec).toRep.rhoB x a) =
      (cocycleOfSection E sec).toRep.rhoB x (derRestrB E d a) +
        (cocycleOfSection E sec).toRep.rhoB ((derBar E sec d).toLieDerivation x) a := by
  apply E.inclA_injective
  simp only [NonAbelianTwoCocycle.toRep_rhoB, map_add, inclA_derRestrB,
    inclA_cocycleOfSection_rhoB, d.1.toLieDerivation.apply_lie_eq_add]
  have hdx := (sec.inclA_coordB_add_secA (d.1.toLieDerivation (sec.secA x))).symm
  have hproj : E.projA (d.1.toLieDerivation (sec.secA x)) =
      (derBar E sec d).toLieDerivation x := rfl
  rw [hdx, hproj, add_lie, bracket_inclA_inclA_eq_zero, zero_add, add_comm]

private lemma derBar_bd3 (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (v : V) (a : B) :
    derRestrM E d ((cocycleOfSection E sec).toRep.mu v a) =
      (cocycleOfSection E sec).toRep.mu ((derBar E sec d).toLinearMap v) a +
        (cocycleOfSection E sec).toRep.mu v (derRestrB E d a) := by
  apply E.inclV_injective
  simp only [NonAbelianTwoCocycle.toRep_mu]
  rw [← neg_inj, inclV_derRestrM]
  conv_lhs =>
    rw [← map_neg, inclV_cocycleOfSection_mu, neg_neg, d.1.map_lie_mod]
  conv_rhs =>
    rw [map_add, neg_add, inclV_cocycleOfSection_mu, neg_neg,
      inclV_cocycleOfSection_mu, neg_neg]
  rw [← inclA_derRestrB E d a]
  have hdv := (sec.inclV_coordM_add_secV (d.1.toLinearMap (sec.secV v))).symm
  have hproj : E.projV (d.1.toLinearMap (sec.secV v)) = (derBar E sec d).toLinearMap v := rfl
  rw [hdv, hproj, lie_add, bracket_inclA_inclV_eq_zero, zero_add]

omit [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma derBar_bd4 (E : NonAbelianExtension T S) (d : derSub E) (m : M) :
    derRestrB E d (S m) = S (derRestrM E d m) := by
  apply E.inclA_injective
  rw [inclA_derRestrB, ← E.op_inclV, ← d.1.map_op, ← inclV_derRestrM, E.op_inclV]

/-- Natural restriction/projection Lie algebra homomorphism `Der_B(E) →ₗ⁅R⁆ g(A, B)` sending
`d_E = (d_{\hat A}, d_{\hat V})` to
`((p ∘ d_{\hat A} ∘ s_A, p ∘ d_{\hat V} ∘ s_V), (d_{\hat A}|_B, d_{\hat V}|_M))`. -/
noncomputable def derInduceHom (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    derSub E →ₗ⁅R⁆ CompatibleDerivPair (cocycleOfSection E sec).toRep where
  toFun d :=
    { dA := derBar E sec d
      dB := derRestrB E d
      dM := derRestrM E d
      bd1' := derBar_bd1 E sec d
      bd2' := derBar_bd2 E sec d
      bd3' := derBar_bd3 E sec d
      bd4' := fun m ↦ derBar_bd4 E d m }
  map_add' d₁ d₂ := CompatibleDerivPair.ext
    (LieAlgebra.RelRotaBaxter.Derivation.ext
      (LieDerivation.ext fun x ↦ by
        change E.projA ((d₁.1 + d₂.1).toLieDerivation (sec.secA x)) =
          E.projA (d₁.1.toLieDerivation (sec.secA x)) +
            E.projA (d₂.1.toLieDerivation (sec.secA x))
        simp only [LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
          LieDerivation.add_apply, map_add])
      (LinearMap.ext fun v ↦ by
        change E.projV ((d₁.1 + d₂.1).toLinearMap (sec.secV v)) =
          E.projV (d₁.1.toLinearMap (sec.secV v)) + E.projV (d₂.1.toLinearMap (sec.secV v))
        simp only [LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap, LinearMap.add_apply,
          map_add]))
    (LinearMap.ext fun a ↦ E.inclA_injective <| by
      change E.inclA (derRestrB E (d₁ + d₂) a) = E.inclA (derRestrB E d₁ a + derRestrB E d₂ a)
      simp only [map_add, inclA_derRestrB,
        show (d₁ + d₂).1 = d₁.1 + d₂.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation, LieDerivation.add_apply])
    (LinearMap.ext fun m ↦ E.inclV_injective <| by
      change E.inclV (derRestrM E (d₁ + d₂) m) = E.inclV (derRestrM E d₁ m + derRestrM E d₂ m)
      simp only [map_add, inclV_derRestrM,
        show (d₁ + d₂).1 = d₁.1 + d₂.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap, LinearMap.add_apply])
  map_smul' c d := CompatibleDerivPair.ext
    (LieAlgebra.RelRotaBaxter.Derivation.ext
      (LieDerivation.ext fun x ↦ by
        change E.projA ((c • d.1).toLieDerivation (sec.secA x)) =
          c • E.projA (d.1.toLieDerivation (sec.secA x))
        simp only [LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation,
          LieDerivation.smul_apply, map_smul])
      (LinearMap.ext fun v ↦ by
        change E.projV ((c • d.1).toLinearMap (sec.secV v)) =
          c • E.projV (d.1.toLinearMap (sec.secV v))
        simp only [LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap, LinearMap.smul_apply,
          map_smul]))
    (LinearMap.ext fun a ↦ E.inclA_injective <| by
      change E.inclA (derRestrB E (c • d) a) = E.inclA (c • derRestrB E d a)
      simp only [map_smul, inclA_derRestrB,
        show (c • d).1 = c • d.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation, LieDerivation.smul_apply])
    (LinearMap.ext fun m ↦ E.inclV_injective <| by
      change E.inclV (derRestrM E (c • d) m) = E.inclV (c • derRestrM E d m)
      simp only [map_smul, inclV_derRestrM,
        show (c • d).1 = c • d.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap, LinearMap.smul_apply])
  map_lie' {d₁ d₂} := CompatibleDerivPair.ext
    (LieAlgebra.RelRotaBaxter.Derivation.ext
      (LieDerivation.ext fun x ↦ by
        change E.projA (⁅d₁.1, d₂.1⁆.toLieDerivation (sec.secA x)) =
          E.projA (d₁.1.toLieDerivation
            (sec.secA (E.projA (d₂.1.toLieDerivation (sec.secA x))))) -
          E.projA (d₂.1.toLieDerivation (sec.secA (E.projA (d₁.1.toLieDerivation (sec.secA x)))))
        rw [LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply,
          map_sub]
        have h1 := derSub_projA_eq_of_projA_eq E d₁.2 (x₁ := d₂.1.toLieDerivation (sec.secA x))
          (x₂ := sec.secA (E.projA (d₂.1.toLieDerivation (sec.secA x)))) (by simp)
        have h2 := derSub_projA_eq_of_projA_eq E d₂.2 (x₁ := d₁.1.toLieDerivation (sec.secA x))
          (x₂ := sec.secA (E.projA (d₁.1.toLieDerivation (sec.secA x)))) (by simp)
        rw [h1, h2])
      (LinearMap.ext fun v ↦ by
        change E.projV (⁅d₁.1, d₂.1⁆.toLinearMap (sec.secV v)) =
          E.projV (d₁.1.toLinearMap (sec.secV (E.projV (d₂.1.toLinearMap (sec.secV v))))) -
          E.projV (d₂.1.toLinearMap (sec.secV (E.projV (d₁.1.toLinearMap (sec.secV v)))))
        simp only [LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, Ring.lie_def,
          LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
        have h1 := derSub_projV_eq_of_projV_eq E d₁.2 (v₁ := d₂.1.toLinearMap (sec.secV v))
          (v₂ := sec.secV (E.projV (d₂.1.toLinearMap (sec.secV v)))) (by simp)
        have h2 := derSub_projV_eq_of_projV_eq E d₂.2 (v₁ := d₁.1.toLinearMap (sec.secV v))
          (v₂ := sec.secV (E.projV (d₁.1.toLinearMap (sec.secV v)))) (by simp)
        rw [h1, h2]))
    (LinearMap.ext fun a ↦ E.inclA_injective <| by
      change E.inclA (derRestrB E ⁅d₁, d₂⁆ a) =
        E.inclA (derRestrB E d₁ (derRestrB E d₂ a) - derRestrB E d₂ (derRestrB E d₁ a))
      simp only [map_sub, inclA_derRestrB, LieSubalgebra.coe_bracket,
        LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation, LieDerivation.lie_apply])
    (LinearMap.ext fun m ↦ E.inclV_injective <| by
      change E.inclV (derRestrM E ⁅d₁, d₂⁆ m) =
        E.inclV (derRestrM E d₁ (derRestrM E d₂ m) - derRestrM E d₂ (derRestrM E d₁ m))
      simp only [map_sub, inclV_derRestrM, LieSubalgebra.coe_bracket,
        LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp])

@[simp]
theorem derInduceHom_dA_toLieDerivation_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (d : derSub E) (x : A) :
    (derInduceHom E sec d).dA.toLieDerivation x =
      E.projA (d.1.toLieDerivation (sec.secA x)) := by
  rfl

@[simp]
theorem derInduceHom_dA_toLinearMap_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (d : derSub E) (v : V) :
    (derInduceHom E sec d).dA.toLinearMap v =
      E.projV (d.1.toLinearMap (sec.secV v)) := by
  rfl

theorem derInduceHom_dA_projA (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (x : E.EAlg) :
    (derInduceHom E sec d).dA.toLieDerivation (E.projA x) = E.projA (d.1.toLieDerivation x) := by
  rw [derInduceHom_dA_toLieDerivation_apply]
  exact derSub_projA_eq_of_projA_eq E d.2 (by simp)

theorem derInduceHom_dA_projV (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (v : E.EMod) :
    (derInduceHom E sec d).dA.toLinearMap (E.projV v) = E.projV (d.1.toLinearMap v) := by
  rw [derInduceHom_dA_toLinearMap_apply]
  exact derSub_projV_eq_of_projV_eq E d.2 (by simp)

@[simp]
theorem inclA_derInduceHom_dB (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (a : B) :
    E.inclA ((derInduceHom E sec d).dB a) = d.1.toLieDerivation (E.inclA a) := by
  exact inclA_derRestrB E d a

@[simp]
theorem inclV_derInduceHom_dM (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (m : M) :
    E.inclV ((derInduceHom E sec d).dM m) = d.1.toLinearMap (E.inclV m) := by
  exact inclV_derRestrM E d m

/-- The base derivation component `(derInduceHom E sec d).dA` is independent of `sec`. -/
theorem derInduceHom_dA_eq_of_section (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) (d : derSub E) :
    (derInduceHom E sec₁ d).dA = (derInduceHom E sec₂ d).dA :=
  LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ by
      simp only [derInduceHom_dA_toLieDerivation_apply]
      exact derSub_projA_eq_of_projA_eq E d.2 (by simp))
    (LinearMap.ext fun v ↦ by
      simp only [derInduceHom_dA_toLinearMap_apply]
      exact derSub_projV_eq_of_projV_eq E d.2 (by simp))

/-- The `B`-endomorphism component `(derInduceHom E sec d).dB` is independent of `sec`. -/
theorem derInduceHom_dB_eq (E : NonAbelianExtension T S) (sec₁ sec₂ : ExtensionSection E)
    (d : derSub E) :
    (derInduceHom E sec₁ d).dB = (derInduceHom E sec₂ d).dB := by
  rfl

/-- The `M`-endomorphism component `(derInduceHom E sec d).dM` is independent of `sec`. -/
theorem derInduceHom_dM_eq (E : NonAbelianExtension T S) (sec₁ sec₂ : ExtensionSection E)
    (d : derSub E) :
    (derInduceHom E sec₁ d).dM = (derInduceHom E sec₂ d).dM := by
  rfl

/-- A compatible pair `p ∈ CompatibleDerivPair (cocycleOfSection E sec).toRep` is inducible
(extensible) with respect to `E` if it lies in the range of `derInduceHom E sec`. -/
def IsDerivInducible (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) : Prop :=
  p ∈ Set.range (derInduceHom E sec)

/-- Defining equivalence for `IsDerivInducible`. -/
theorem isDerivInducible_def (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) :
    IsDerivInducible E sec p ↔ p ∈ Set.range (derInduceHom E sec) :=
  Iff.rfl

/-- Equivalence between `IsDerivInducible` and `IsDerivPairInducible` on components. -/
theorem isDerivInducible_iff_isDerivPairInducible (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) :
    IsDerivInducible E sec p ↔ IsDerivPairInducible E p.dA p.dB p.dM := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, derInduceHom_dA_projA E sec d, derInduceHom_dA_projV E sec d,
      fun a ↦ (inclA_derInduceHom_dB E sec d a).symm,
      fun m ↦ (inclV_derInduceHom_dM E sec d m).symm⟩
  · rintro ⟨d, h1, h2, h3, h4⟩
    refine ⟨d, CompatibleDerivPair.ext (LieAlgebra.RelRotaBaxter.Derivation.ext
      (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_))
      (LinearMap.ext fun a ↦ E.inclA_injective ?_)
      (LinearMap.ext fun m ↦ E.inclV_injective ?_)⟩
    · simpa only [derInduceHom_dA_toLieDerivation_apply, sec.projA_secA] using
        (h1 (sec.secA x)).symm
    · simpa only [derInduceHom_dA_toLinearMap_apply, sec.projV_secV] using
        (h2 (sec.secV v)).symm
    · rw [inclA_derInduceHom_dB, h3]
    · rw [inclV_derInduceHom_dM, h4]

/-- Triple `(dA, dB, dM)` is inducible iff it lifts to an inducible `CompatibleDerivPair`. -/
theorem isDerivPairInducible_iff_compatible (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : Module.End R B) (dM : Module.End R M) :
    IsDerivPairInducible E dA dB dM ↔
      ∃ p : CompatibleDerivPair (cocycleOfSection E sec).toRep,
        p.dA = dA ∧ p.dB = dB ∧ p.dM = dM ∧ IsDerivInducible E sec p := by
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    refine ⟨derInduceHom E sec d,
      LieAlgebra.RelRotaBaxter.Derivation.ext
        (LieDerivation.ext fun x ↦ by
          simpa only [derInduceHom_dA_toLieDerivation_apply, sec.projA_secA] using
            (h1 (sec.secA x)).symm)
        (LinearMap.ext fun v ↦ by
          simpa only [derInduceHom_dA_toLinearMap_apply, sec.projV_secV] using
            (h2 (sec.secV v)).symm),
      LinearMap.ext fun a ↦ E.inclA_injective (by rw [inclA_derInduceHom_dB, h3]),
      LinearMap.ext fun m ↦ E.inclV_injective (by rw [inclV_derInduceHom_dM, h4]),
      ⟨d, rfl⟩⟩
  · rintro ⟨p, rfl, rfl, rfl, hp⟩
    exact (isDerivInducible_iff_isDerivPairInducible E sec p).mp hp

/-- The Wells map `W : g(A, B) →ₗ[R] H²(A, B)` associated to an abelian extension `E` and
section `sec`. -/
noncomputable def derivWellsMap (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    CompatibleDerivPair (cocycleOfSection E sec).toRep →ₗ[R]
      secondCohomology (cocycleOfSection E sec).toRep where
  toFun p := cohomologyDerivAction (cocycleOfSection E sec).toRep p
    (secondCohomologyMk (cocycleOfSection E sec).toRep (cocycleOfSection E sec).toTwoCocycle)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp]
theorem derivWellsMap_apply (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) :
    derivWellsMap E sec p =
      secondCohomologyMk (cocycleOfSection E sec).toRep
        (twoCocycleDerivAction (cocycleOfSection E sec).toRep p
          (cocycleOfSection E sec).toTwoCocycle) := by
  change cohomologyDerivAction (cocycleOfSection E sec).toRep p
    (secondCohomologyMk (cocycleOfSection E sec).toRep (cocycleOfSection E sec).toTwoCocycle) = _
  rw [cohomologyDerivAction_mk]

omit [LieRingModule B M] [LieModule.IsRelRotaBaxterOp S] [IsLieAbelian B]
  [LieModule.IsTrivial B M] in
private lemma castSecondCohomology_mk_eq {rep₁ rep₂ : Rep T S} (hrep : rep₁ = rep₂)
    (c₁ : twoCocycle rep₁) (c₂ : twoCocycle rep₂)
    (hdiff : ∃ φ : OneCochain R A V B M,
      (∀ x y : A, c₁.1.1 x y - c₂.1.1 x y = (d12 rep₂ φ).1 x y) ∧
      (∀ (x : A) (v : V), c₁.1.2.1 x v - c₂.1.2.1 x v = (d12 rep₂ φ).2.1 x v) ∧
      (∀ v : V, c₁.1.2.2 v - c₂.1.2.2 v = (d12 rep₂ φ).2.2 v)) :
    hrep ▸ secondCohomologyMk rep₁ c₁ = secondCohomologyMk rep₂ c₂ := by
  subst hrep
  change secondCohomologyMk rep₁ c₁ = secondCohomologyMk rep₁ c₂
  rw [secondCohomologyMk_eq_iff]
  rcases hdiff with ⟨φ, h1, h2, h3⟩
  refine ⟨φ, Subtype.ext ?_⟩
  refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
  · simpa [coe_d12Cocycle] using h1 x y
  · simpa [coe_d12Cocycle] using h2 x v
  · simpa [coe_d12Cocycle] using h3 v

omit [LieRingModule B M] [LieModule.IsRelRotaBaxterOp S] [IsLieAbelian B]
  [LieModule.IsTrivial B M] in
private lemma castSecondCohomology_action_mk {rep₁ rep₂ : Rep T S} (hrep : rep₁ = rep₂)
    (p₁ : CompatibleDerivPair rep₁) (p₂ : CompatibleDerivPair rep₂)
    (hpA : p₁.dA = p₂.dA) (hpB : p₁.dB = p₂.dB) (hpM : p₁.dM = p₂.dM)
    (c₁ : twoCocycle rep₁) (c₂ : twoCocycle rep₂)
    (hc : hrep ▸ secondCohomologyMk rep₁ c₁ = secondCohomologyMk rep₂ c₂) :
    hrep ▸ cohomologyDerivAction rep₁ p₁ (secondCohomologyMk rep₁ c₁) =
      cohomologyDerivAction rep₂ p₂ (secondCohomologyMk rep₂ c₂) := by
  subst hrep
  have hp : p₁ = p₂ := CompatibleDerivPair.ext hpA hpB hpM
  subst hp
  change cohomologyDerivAction rep₁ p₁ (secondCohomologyMk rep₁ c₁) =
    cohomologyDerivAction rep₁ p₁ (secondCohomologyMk rep₁ c₂)
  change secondCohomologyMk rep₁ c₁ = secondCohomologyMk rep₁ c₂ at hc
  rw [hc]

omit [LieRingModule B M] [LieModule.IsRelRotaBaxterOp S] [IsLieAbelian B]
  [LieModule.IsTrivial B M] in
private lemma recSecondCohomology_eq_zero_iff {rep₁ rep₂ : Rep T S} (hrep : rep₁ = rep₂)
    (q : secondCohomology rep₁) :
    hrep ▸ q = 0 ↔ q = 0 := by
  subst hrep
  rfl

/-- Section independence of the Wells map `W`: changing sections transports
`derivWellsMap E sec₁ p₁` along the canonical equality of representations to
`derivWellsMap E sec₂ p₂`. -/
theorem derivWellsMap_eq_of_section (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E)
    (p₁ : CompatibleDerivPair (cocycleOfSection E sec₁).toRep)
    (p₂ : CompatibleDerivPair (cocycleOfSection E sec₂).toRep)
    (hpA : p₁.dA = p₂.dA) (hpB : p₁.dB = p₂.dB) (hpM : p₁.dM = p₂.dM) :
    cocycleOfSection_toRep_eq_of_section E sec₁ sec₂ ▸ derivWellsMap E sec₁ p₁ =
      derivWellsMap E sec₂ p₂ := by
  rcases (NonAbelianTwoCocycle.isEquivBy_def _ _ _ _).mp
      (cocycleOfSection_isEquivBy E sec₁ sec₂) with ⟨h1, _, _, _, h5, h6⟩
  have hmk : cocycleOfSection_toRep_eq_of_section E sec₁ sec₂ ▸
      secondCohomologyMk (cocycleOfSection E sec₁).toRep (cocycleOfSection E sec₁).toTwoCocycle =
      secondCohomologyMk (cocycleOfSection E sec₂).toRep
        (cocycleOfSection E sec₂).toTwoCocycle := by
    refine castSecondCohomology_mk_eq _ _ _
      ⟨(sectionDiffA E sec₁ sec₂, sectionDiffV E sec₁ sec₂), fun x y ↦ ?_, fun x v ↦ ?_,
        fun v ↦ ?_⟩
    · simpa [NonAbelianTwoCocycle.coe_toTwoCocycle, trivial_lie_zero] using h1 x y
    · simpa [NonAbelianTwoCocycle.coe_toTwoCocycle, trivial_lie_zero] using
        by rw [h6 x v]; simp [trivial_lie_zero]; abel
    · simpa [NonAbelianTwoCocycle.coe_toTwoCocycle] using by rw [h5 v]; abel
  exact castSecondCohomology_action_mk (cocycleOfSection_toRep_eq_of_section E sec₁ sec₂)
    p₁ p₂ hpA hpB hpM _ _ hmk

/-- Vanishing of the Wells map `derivWellsMap` is independent of the choice of section. -/
theorem derivWellsMap_eq_zero_iff_of_section (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E)
    (p₁ : CompatibleDerivPair (cocycleOfSection E sec₁).toRep)
    (p₂ : CompatibleDerivPair (cocycleOfSection E sec₂).toRep)
    (hpA : p₁.dA = p₂.dA) (hpB : p₁.dB = p₂.dB) (hpM : p₁.dM = p₂.dM) :
    derivWellsMap E sec₁ p₁ = 0 ↔ derivWellsMap E sec₂ p₂ = 0 := by
  have h := derivWellsMap_eq_of_section E sec₁ sec₂ p₁ p₂ hpA hpB hpM
  rw [← recSecondCohomology_eq_zero_iff (cocycleOfSection_toRep_eq_of_section E sec₁ sec₂), h]

private noncomputable def coordBSectionMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (d : derSub E) : A →ₗ[R] B :=
  sec.coordB.comp (d.1.toLieDerivation.toLinearMap.comp sec.secA)

private noncomputable def coordMSectionMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (d : derSub E) : V →ₗ[R] M :=
  sec.coordM.comp (d.1.toLinearMap.comp sec.secV)

omit [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
private lemma coordBSectionMap_apply (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (x : A) :
    coordBSectionMap E sec d x = sec.coordB (d.1.toLieDerivation (sec.secA x)) :=
  rfl

omit [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
  [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
private lemma coordMSectionMap_apply (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : derSub E) (v : V) :
    coordMSectionMap E sec d v = sec.coordM (d.1.toLinearMap (sec.secV v)) :=
  rfl

private lemma d12_coord_eq_cochainTwoDerivAction (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (d : derSub E) :
    d12 (cocycleOfSection E sec).toRep (coordBSectionMap E sec d, coordMSectionMap E sec d) =
      cochainTwoDerivAction (derInduceHom E sec d) (cocycleOfSection E sec).toTwoCochain := by
  let ζ := coordBSectionMap E sec d
  let η := coordMSectionMap E sec d
  have hζ : ∀ x : A, E.inclA (ζ x) =
      d.1.toLieDerivation (sec.secA x) - sec.secA ((derInduceHom E sec d).dA.toLieDerivation x) :=
    fun x ↦ by simp [ζ]
  have hη : ∀ v : V, E.inclV (η v) =
      d.1.toLinearMap (sec.secV v) - sec.secV ((derInduceHom E sec d).dA.toLinearMap v) :=
    fun v ↦ by simp [η]
  refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ E.inclA_injective ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ E.inclV_injective ?_)
      (LinearMap.ext fun v ↦ E.inclA_injective ?_))
  · change E.inclA ((d12 (cocycleOfSection E sec).toRep (ζ, η)).1 x y) =
      E.inclA ((cochainTwoDerivAction (derInduceHom E sec d)
        (cocycleOfSection E sec).toTwoCochain).1 x y)
    simp only [d12_fst_apply, cochainTwoDerivAction_fst, NonAbelianTwoCocycle.toRep_rhoB,
      NonAbelianTwoCocycle.toTwoCochain_fst, map_sub, inclA_cocycleOfSection_rhoB,
      inclA_derInduceHom_dB, inclA_cocycleOfSection_omega, hζ, lie_sub,
      d.1.toLieDerivation.apply_lie_eq_add, map_add,
      (derInduceHom E sec d).dA.toLieDerivation.apply_lie_eq_add,
      ← lie_skew (sec.secA y) (d.1.toLieDerivation (sec.secA x)),
      ← lie_skew (sec.secA y) (sec.secA ((derInduceHom E sec d).dA.toLieDerivation x))]
    abel
  · change E.inclV ((d12 (cocycleOfSection E sec).toRep (ζ, η)).2.1 x v) =
      E.inclV ((cochainTwoDerivAction (derInduceHom E sec d)
        (cocycleOfSection E sec).toTwoCochain).2.1 x v)
    simp only [d12_snd_fst_apply, cochainTwoDerivAction_snd_fst, NonAbelianTwoCocycle.toRep_mu,
      NonAbelianTwoCocycle.toRep_rhoM, NonAbelianTwoCocycle.toTwoCochain_snd_fst, map_sub,
      map_add, map_neg, inclV_cocycleOfSection_mu, inclV_cocycleOfSection_rhoM,
      inclV_derInduceHom_dM, inclV_cocycleOfSection_varpi, hζ, hη, sub_lie, lie_sub,
      d.1.map_lie_mod, (derInduceHom E sec d).dA.map_lie_mod]
    abel
  · change E.inclA ((d12 (cocycleOfSection E sec).toRep (ζ, η)).2.2 v) =
      E.inclA ((cochainTwoDerivAction (derInduceHom E sec d)
        (cocycleOfSection E sec).toTwoCochain).2.2 v)
    simp only [d12_snd_snd_apply, cochainTwoDerivAction_snd_snd,
      NonAbelianTwoCocycle.toTwoCochain_snd_snd, map_add, map_neg, map_sub,
      ← E.op_inclV, inclA_derInduceHom_dB, inclA_cocycleOfSection_chi, hζ, hη,
      d.1.map_op, (derInduceHom E sec d).dA.map_op]
    abel

private noncomputable def liftedAlgMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) : E.EAlg →ₗ[R] E.EAlg where
  toFun x :=
    E.inclA (p.dB (sec.coordB x) + ζ (E.projA x)) + sec.secA (p.dA.toLieDerivation (E.projA x))
  map_add' x y := by simp only [map_add]; abel
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, smul_add,
      show E.inclA (r • p.dB (sec.coordB x) + r • ζ (E.projA x)) =
        r • E.inclA (p.dB (sec.coordB x) + ζ (E.projA x)) by rw [← smul_add, map_smul]]

private lemma liftedAlgMap_inclA (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (a : B) :
    liftedAlgMap E sec p ζ (E.inclA a) = E.inclA (p.dB a) := by
  simp [liftedAlgMap]

private lemma liftedAlgMap_projA (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (x : E.EAlg) :
    E.projA (liftedAlgMap E sec p ζ x) = p.dA.toLieDerivation (E.projA x) := by
  simp [liftedAlgMap]

private lemma liftedAlgMap_decomp (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (a : B) (x₀ : A) :
    liftedAlgMap E sec p ζ (E.inclA a + sec.secA x₀) =
      E.inclA (p.dB a + ζ x₀) + sec.secA (p.dA.toLieDerivation x₀) := by
  simp [liftedAlgMap]

private noncomputable def liftedModMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (η : V →ₗ[R] M) : E.EMod →ₗ[R] E.EMod where
  toFun v :=
    E.inclV (p.dM (sec.coordM v) + η (E.projV v)) + sec.secV (p.dA.toLinearMap (E.projV v))
  map_add' u v := by simp only [map_add]; abel
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply, smul_add,
      show E.inclV (r • p.dM (sec.coordM v) + r • η (E.projV v)) =
        r • E.inclV (p.dM (sec.coordM v) + η (E.projV v)) by rw [← smul_add, map_smul]]

private lemma liftedModMap_inclV (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (η : V →ₗ[R] M) (m : M) :
    liftedModMap E sec p η (E.inclV m) = E.inclV (p.dM m) := by
  simp [liftedModMap]

private lemma liftedModMap_projV (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (η : V →ₗ[R] M) (v : E.EMod) :
    E.projV (liftedModMap E sec p η v) = p.dA.toLinearMap (E.projV v) := by
  simp [liftedModMap]

private lemma liftedModMap_decomp (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (η : V →ₗ[R] M) (m : M) (v₀ : V) :
    liftedModMap E sec p η (E.inclV m + sec.secV v₀) =
      E.inclV (p.dM m + η v₀) + sec.secV (p.dA.toLinearMap v₀) := by
  simp [liftedModMap]

omit [LieModule.IsTrivial B M] in
private lemma algBracket_decomp (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (a b : B) (x₀ y₀ : A) :
    ⁅E.inclA a + sec.secA x₀, E.inclA b + sec.secA y₀⁆ =
      E.inclA ((cocycleOfSection E sec).omega x₀ y₀ +
        (cocycleOfSection E sec).rhoB x₀ b - (cocycleOfSection E sec).rhoB y₀ a) +
        sec.secA ⁅x₀, y₀⁆ := by
  have h1 : ⁅sec.secA x₀, sec.secA y₀⁆ =
      E.inclA ((cocycleOfSection E sec).omega x₀ y₀) + sec.secA ⁅x₀, y₀⁆ := by
    rw [inclA_cocycleOfSection_omega, sub_add_cancel]
  have h2 : ⁅E.inclA a, sec.secA y₀⁆ = -E.inclA ((cocycleOfSection E sec).rhoB y₀ a) := by
    rw [← lie_skew, inclA_cocycleOfSection_rhoB]
  have h3 : ⁅sec.secA x₀, E.inclA b⁆ = E.inclA ((cocycleOfSection E sec).rhoB x₀ b) :=
    (inclA_cocycleOfSection_rhoB E sec x₀ b).symm
  rw [add_lie, lie_add, lie_add, bracket_inclA_inclA_eq_zero, h1, h2, h3, map_sub, map_add]
  abel

omit [IsLieAbelian B] in
private lemma modBracket_decomp (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (a : B) (x₀ : A) (m : M) (v₀ : V) :
    ⁅E.inclA a + sec.secA x₀, E.inclV m + sec.secV v₀⁆ =
      E.inclV ((cocycleOfSection E sec).rhoM x₀ m -
        (cocycleOfSection E sec).mu v₀ a + (cocycleOfSection E sec).varpi x₀ v₀) +
        sec.secV ⁅x₀, v₀⁆ := by
  have h1 : ⁅sec.secA x₀, sec.secV v₀⁆ =
      E.inclV ((cocycleOfSection E sec).varpi x₀ v₀) + sec.secV ⁅x₀, v₀⁆ := by
    rw [inclV_cocycleOfSection_varpi, sub_add_cancel]
  have h2 : ⁅E.inclA a, sec.secV v₀⁆ = -E.inclV ((cocycleOfSection E sec).mu v₀ a) := by
    rw [inclV_cocycleOfSection_mu, neg_neg]
  have h3 : ⁅sec.secA x₀, E.inclV m⁆ = E.inclV ((cocycleOfSection E sec).rhoM x₀ m) :=
    (inclV_cocycleOfSection_rhoM E sec x₀ m).symm
  rw [add_lie, lie_add, lie_add, bracket_inclA_inclV_eq_zero, h1, h2, h3, map_add, map_sub]
  abel

private lemma liftedAlgMap_leibniz (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) (x y : E.EAlg) :
    liftedAlgMap E sec p ζ ⁅x, y⁆ =
      ⁅x, liftedAlgMap E sec p ζ y⁆ - ⁅y, liftedAlgMap E sec p ζ x⁆ := by
  let c := cocycleOfSection E sec
  have hbd2 : ∀ (u : A) (b : B),
      p.dB ((cocycleOfSection E sec).rhoB u b) =
        (cocycleOfSection E sec).rhoB u (p.dB b) +
          (cocycleOfSection E sec).rhoB (p.dA.toLieDerivation u) b := by
    simpa only [NonAbelianTwoCocycle.toRep_rhoB] using p.bd2
  have hwc2 : ∀ u w : A,
      p.dB (c.omega u w) - c.omega (p.dA.toLieDerivation u) w -
          c.omega u (p.dA.toLieDerivation w) =
        c.rhoB u (ζ w) - c.rhoB w (ζ u) - ζ ⁅u, w⁆ := fun u w ↦ by
    have h := congrArg (fun g : TwoCochain R A V B M ↦ g.1 u w) hco
    simpa only [d12_fst_apply, cochainTwoDerivAction_fst,
      NonAbelianTwoCocycle.toRep_rhoB, NonAbelianTwoCocycle.toTwoCochain_fst] using h.symm
  conv_lhs => rw [← sec.inclA_coordB_add_secA x, ← sec.inclA_coordB_add_secA y]
  conv_rhs =>
    arg 1; arg 1; rw [← sec.inclA_coordB_add_secA x]
  conv_rhs =>
    arg 1; arg 2; rw [← sec.inclA_coordB_add_secA y]
  conv_rhs =>
    arg 2; arg 1; rw [← sec.inclA_coordB_add_secA y]
  conv_rhs =>
    arg 2; arg 2; rw [← sec.inclA_coordB_add_secA x]
  set a := sec.coordB x; set x₀ := E.projA x
  set b := sec.coordB y; set y₀ := E.projA y
  rw [algBracket_decomp, liftedAlgMap_decomp, liftedAlgMap_decomp, liftedAlgMap_decomp,
    algBracket_decomp, algBracket_decomp]
  have hskew1 : (cocycleOfSection E sec).omega y₀ (p.dA.toLieDerivation x₀) =
      -(cocycleOfSection E sec).omega (p.dA.toLieDerivation x₀) y₀ :=
    c.omega_skew_eq_neg _ _
  have hskew2 : ⁅y₀, p.dA.toLieDerivation x₀⁆ = -⁅p.dA.toLieDerivation x₀, y₀⁆ :=
    (lie_skew _ _).symm
  have hda := p.dA.toLieDerivation.apply_lie_eq_add x₀ y₀
  have hom : p.dB (c.omega x₀ y₀) =
      c.omega (p.dA.toLieDerivation x₀) y₀ + c.omega x₀ (p.dA.toLieDerivation y₀) +
        (c.rhoB x₀ (ζ y₀) - c.rhoB y₀ (ζ x₀) - ζ ⁅x₀, y₀⁆) := by
    rw [← hwc2 x₀ y₀]
    abel
  simp only [map_add, map_sub, hbd2, hda, hskew1, hskew2, map_neg]
  rw [hom]
  simp only [map_add, map_sub]
  abel

private lemma liftedModMap_map_op (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) (v : E.EMod) :
    E.op (liftedModMap E sec p η v) = liftedAlgMap E sec p ζ (E.op v) := by
  let c := cocycleOfSection E sec
  have hwc3 : ∀ u : V, p.dB (c.chi u) - c.chi (p.dA.toLinearMap u) = S (η u) - ζ (T u) :=
    fun u ↦ by
      have h := congrArg (fun g : TwoCochain R A V B M ↦ g.2.2 u) hco
      have h' : -ζ (T u) + S (η u) =
          p.dB (c.chi u) - c.chi (p.dA.toLinearMap u) := by
        simpa only [d12_snd_snd_apply, cochainTwoDerivAction_snd_snd,
          NonAbelianTwoCocycle.toTwoCochain_snd_snd] using h
      rw [← h']
      abel
  conv_lhs => rw [← sec.inclV_coordM_add_secV v]
  conv_rhs => rw [← sec.inclV_coordM_add_secV v]
  set m := sec.coordM v; set v₀ := E.projV v
  have hop1 : E.op (sec.secV v₀) = E.inclA (c.chi v₀) + sec.secA (T v₀) := by
    rw [inclA_cocycleOfSection_chi, sub_add_cancel]
  have hop2 : E.op (sec.secV (p.dA.toLinearMap v₀)) =
      E.inclA (c.chi (p.dA.toLinearMap v₀)) + sec.secA (T (p.dA.toLinearMap v₀)) := by
    rw [inclA_cocycleOfSection_chi, sub_add_cancel]
  conv_lhs =>
    rw [liftedModMap_decomp, map_add, E.op_inclV, hop2, ← add_assoc, ← map_add]
  conv_rhs =>
    rw [map_add, E.op_inclV, hop1, ← add_assoc, ← map_add, liftedAlgMap_decomp, ← p.dA.map_op]
  have hchi : S (η v₀) =
      p.dB (c.chi v₀) - c.chi (p.dA.toLinearMap v₀) + ζ (T v₀) :=
    sub_eq_iff_eq_add.mp (hwc3 v₀).symm
  have hbal : S (p.dM m + η v₀) + c.chi (p.dA.toLinearMap v₀) =
      p.dB (S m + c.chi v₀) + ζ (T v₀) := by
    rw [map_add, map_add, p.bd4, hchi]
    abel
  rw [hbal]

private lemma liftedModMap_map_lie_mod (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) (x : E.EAlg) (v : E.EMod) :
    liftedModMap E sec p η ⁅x, v⁆ =
      ⁅x, liftedModMap E sec p η v⁆ + ⁅liftedAlgMap E sec p ζ x, v⁆ := by
  let c := cocycleOfSection E sec
  have hbd1 : ∀ (u : A) (m : M),
      p.dM ((cocycleOfSection E sec).rhoM u m) =
        (cocycleOfSection E sec).rhoM u (p.dM m) +
          (cocycleOfSection E sec).rhoM (p.dA.toLieDerivation u) m := by
    simpa only [NonAbelianTwoCocycle.toRep_rhoM] using p.bd1
  have hbd3 : ∀ (u : V) (b : B),
      p.dM ((cocycleOfSection E sec).mu u b) =
        (cocycleOfSection E sec).mu (p.dA.toLinearMap u) b +
          (cocycleOfSection E sec).mu u (p.dB b) := by
    simpa only [NonAbelianTwoCocycle.toRep_mu] using p.bd3
  have hwc1 : ∀ (u : A) (w : V),
      p.dM (c.varpi u w) - c.varpi (p.dA.toLieDerivation u) w - c.varpi u (p.dA.toLinearMap w) =
        -c.mu w (ζ u) + c.rhoM u (η w) - η ⁅u, w⁆ := fun u w ↦ by
    have h := congrArg (fun g : TwoCochain R A V B M ↦ g.2.1 u w) hco
    simpa only [d12_snd_fst_apply, cochainTwoDerivAction_snd_fst,
      NonAbelianTwoCocycle.toRep_mu, NonAbelianTwoCocycle.toRep_rhoM,
      NonAbelianTwoCocycle.toTwoCochain_snd_fst] using h.symm
  conv_lhs => rw [← sec.inclA_coordB_add_secA x, ← sec.inclV_coordM_add_secV v]
  conv_rhs =>
    arg 1; arg 1; rw [← sec.inclA_coordB_add_secA x]
  conv_rhs =>
    arg 1; arg 2; rw [← sec.inclV_coordM_add_secV v]
  conv_rhs =>
    arg 2; arg 1; rw [← sec.inclA_coordB_add_secA x]
  conv_rhs =>
    arg 2; arg 2; rw [← sec.inclV_coordM_add_secV v]
  set a := sec.coordB x; set x₀ := E.projA x
  set m := sec.coordM v; set v₀ := E.projV v
  rw [modBracket_decomp, liftedModMap_decomp, liftedModMap_decomp, liftedAlgMap_decomp,
    modBracket_decomp, modBracket_decomp]
  have hvp : p.dM (c.varpi x₀ v₀) =
      c.varpi (p.dA.toLieDerivation x₀) v₀ + c.varpi x₀ (p.dA.toLinearMap v₀) +
        (-c.mu v₀ (ζ x₀) + c.rhoM x₀ (η v₀) - η ⁅x₀, v₀⁆) := by
    rw [← hwc1 x₀ v₀]
    abel
  simp only [map_add, map_sub, hbd1, hbd3, p.dA.map_lie_mod]
  rw [hvp]
  simp only [map_add, map_sub, map_neg]
  dsimp only [c]
  abel

private noncomputable def liftedDerivationOfCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) :
    LieAlgebra.RelRotaBaxter.Derivation E.op where
  toLieDerivation :=
    { toLinearMap := liftedAlgMap E sec p ζ
      leibniz' := liftedAlgMap_leibniz E sec p ζ η hco }
  toLinearMap := liftedModMap E sec p η
  map_op' := liftedModMap_map_op E sec p ζ η hco
  map_lie_mod' := liftedModMap_map_lie_mod E sec p ζ η hco

private lemma liftedDerivationOfCocycle_mem (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) :
    liftedDerivationOfCocycle E sec p ζ η hco ∈ derSub E :=
  (mem_derSub_iff E _).mpr ⟨fun a ↦ ⟨p.dB a, liftedAlgMap_inclA E sec p ζ a⟩,
    fun m ↦ ⟨p.dM m, liftedModMap_inclV E sec p η m⟩⟩

private lemma derInduceHom_liftedDerivationOfCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
      cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain) :
    derInduceHom E sec
      ⟨liftedDerivationOfCocycle E sec p ζ η hco,
        liftedDerivationOfCocycle_mem E sec p ζ η hco⟩ = p := by
  refine CompatibleDerivPair.ext (LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_))
    (LinearMap.ext fun a ↦ E.inclA_injective ?_)
    (LinearMap.ext fun m ↦ E.inclV_injective ?_)
  · change E.projA (liftedAlgMap E sec p ζ (sec.secA x)) = p.dA.toLieDerivation x
    rw [liftedAlgMap_projA, sec.projA_secA]
  · change E.projV (liftedModMap E sec p η (sec.secV v)) = p.dA.toLinearMap v
    rw [liftedModMap_projV, sec.projV_secV]
  · rw [inclA_derInduceHom_dB]
    exact liftedAlgMap_inclA E sec p ζ a
  · rw [inclV_derInduceHom_dM]
    exact liftedModMap_inclV E sec p η m

/-- A compatible derivation pair `p : CompatibleDerivPair (cocycleOfSection E sec).toRep` is
inducible with respect to `E` iff its image under `derivWellsMap E sec` vanishes. -/
theorem isDerivInducible_iff_wells_eq_zero (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : CompatibleDerivPair (cocycleOfSection E sec).toRep) :
    IsDerivInducible E sec p ↔ derivWellsMap E sec p = 0 := by
  rw [isDerivInducible_def, derivWellsMap_apply, secondCohomologyMk_eq_zero_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨(coordBSectionMap E sec d, coordMSectionMap E sec d), Subtype.ext ?_⟩
    rw [coe_d12Cocycle, coe_twoCocycleDerivAction, NonAbelianTwoCocycle.coe_toTwoCocycle]
    exact d12_coord_eq_cochainTwoDerivAction E sec d
  · rintro ⟨⟨ζ, η⟩, hφ⟩
    have hco : d12 (cocycleOfSection E sec).toRep (ζ, η) =
        cochainTwoDerivAction p (cocycleOfSection E sec).toTwoCochain := by
      have hv := congrArg (fun g : twoCocycle (cocycleOfSection E sec).toRep ↦
        (g : TwoCochain R A V B M)) hφ
      simpa only [coe_d12Cocycle, coe_twoCocycleDerivAction,
        NonAbelianTwoCocycle.coe_toTwoCocycle] using hv
    exact ⟨⟨liftedDerivationOfCocycle E sec p ζ η hco,
      liftedDerivationOfCocycle_mem E sec p ζ η hco⟩,
      derInduceHom_liftedDerivationOfCocycle E sec p ζ η hco⟩

/-- Pair/triple formulation of derivation inducibility: `(dA, dB, dM)` is inducible iff it
satisfies `IsCompatibleDerivPair` and `derivWellsMap E sec` vanishes on it. -/
theorem isDerivPairInducible_iff (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (dA : LieAlgebra.RelRotaBaxter.Derivation T) (dB : Module.End R B) (dM : Module.End R M) :
    IsDerivPairInducible E dA dB dM ↔
      ∃ h : IsCompatibleDerivPair (cocycleOfSection E sec).toRep dA dB dM,
        derivWellsMap E sec (CompatibleDerivPair.ofIsCompatibleDerivPair h) = 0 := by
  rw [isDerivPairInducible_iff_compatible E sec dA dB dM]
  constructor
  · rintro ⟨p, rfl, rfl, rfl, hp⟩
    refine ⟨p.isCompatibleDerivPair, ?_⟩
    have hp_eq : CompatibleDerivPair.ofIsCompatibleDerivPair p.isCompatibleDerivPair = p :=
      CompatibleDerivPair.ext (by simp) (by simp) (by simp)
    rw [hp_eq]
    exact (isDerivInducible_iff_wells_eq_zero E sec p).mp hp
  · rintro ⟨h, hw⟩
    exact ⟨CompatibleDerivPair.ofIsCompatibleDerivPair h, by simp, by simp, by simp,
      (isDerivInducible_iff_wells_eq_zero E sec _).mpr hw⟩

/-- The image of `derInduceHom E sec` equals the kernel of the Wells map `derivWellsMap E sec`.
-/
theorem derInduceHom_range_eq_ker_derivWellsMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    (derInduceHom E sec).range.toSubmodule = LinearMap.ker (derivWellsMap E sec) := by
  ext p
  rw [LieSubalgebra.mem_toSubmodule, LieHom.mem_range, LinearMap.mem_ker]
  exact isDerivInducible_iff_wells_eq_zero E sec p

/-- Exactness of `Der_B(E) → g(A, B) → H²(A, B)`. -/
theorem exact_derInduceHom_derivWellsMap (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Function.Exact (derInduceHom E sec) (derivWellsMap E sec) := fun p ↦
  (isDerivInducible_iff_wells_eq_zero E sec p).symm

private noncomputable def derivationOfOneCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : oneCocycle (cocycleOfSection E sec).toRep) :
    LieAlgebra.RelRotaBaxter.Derivation E.op :=
  let c := cocycleOfSection E sec
  have h1 : ∀ x y : A, c.rhoB x (φ.1.1 y) - c.rhoB y (φ.1.1 x) = φ.1.1 ⁅x, y⁆ := by
    simpa only [NonAbelianTwoCocycle.toRep_rhoB] using ((mem_oneCocycle_iff c.toRep).mp φ.2).1
  have h2 : ∀ (x : A) (v : V), c.mu v (φ.1.1 x) + φ.1.2 ⁅x, v⁆ = c.rhoM x (φ.1.2 v) := by
    simpa only [NonAbelianTwoCocycle.toRep_mu, NonAbelianTwoCocycle.toRep_rhoM] using
      ((mem_oneCocycle_iff c.toRep).mp φ.2).2.1
  have h3 : ∀ v : V, φ.1.1 (T v) = S (φ.1.2 v) :=
    ((mem_oneCocycle_iff c.toRep).mp φ.2).2.2
  have hrB : ∀ (x : E.EAlg) (a : B), ⁅x, E.inclA a⁆ = E.inclA (c.rhoB (E.projA x) a) := by
    intro x a
    conv_lhs => rw [← sec.inclA_coordB_add_secA x]
    rw [add_lie, bracket_inclA_inclA_eq_zero, zero_add, inclA_cocycleOfSection_rhoB]
  have hrM : ∀ (x : E.EAlg) (m : M), ⁅x, E.inclV m⁆ = E.inclV (c.rhoM (E.projA x) m) := by
    intro x m
    conv_lhs => rw [← sec.inclA_coordB_add_secA x]
    rw [add_lie, bracket_inclA_inclV_eq_zero, zero_add, inclV_cocycleOfSection_rhoM]
  have hmu : ∀ (a : B) (v : E.EMod), ⁅E.inclA a, v⁆ = -E.inclV (c.mu (E.projV v) a) := by
    intro a v
    conv_lhs => rw [← sec.inclV_coordM_add_secV v]
    rw [lie_add, bracket_inclA_inclV_eq_zero, zero_add, inclV_cocycleOfSection_mu, neg_neg]
  { toLieDerivation :=
      { toLinearMap := E.inclA.toLinearMap.comp (φ.1.1.comp E.projA.toLinearMap)
        leibniz' := fun x y ↦ by
          simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
            ← h1 (E.projA x) (E.projA y), map_sub, hrB x (φ.1.1 (E.projA y)),
            hrB y (φ.1.1 (E.projA x))] }
    toLinearMap := E.inclV.comp (φ.1.2.comp E.projV)
    map_op' v := by
      simp only [LinearMap.comp_apply, LieDerivation.mk_coe, LieHom.coe_toLinearMap,
        E.op_inclV, E.projA_op, h3]
    map_lie_mod' x v := by
      simp only [LinearMap.comp_apply, LieDerivation.mk_coe, LieHom.coe_toLinearMap,
        E.projV_bracket]
      have hsub : φ.1.2 ⁅E.projA x, E.projV v⁆ =
          c.rhoM (E.projA x) (φ.1.2 (E.projV v)) - c.mu (E.projV v) (φ.1.1 (E.projA x)) :=
        eq_sub_of_add_eq' (h2 (E.projA x) (E.projV v))
      rw [hsub, map_sub, hrM x (φ.1.2 (E.projV v)), hmu (φ.1.1 (E.projA x)) v]
      abel }

private lemma derivationOfOneCocycle_mem (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : oneCocycle (cocycleOfSection E sec).toRep) :
    derivationOfOneCocycle E sec φ ∈ derSub E := by
  refine (mem_derSub_iff E _).mpr ⟨fun a ↦ ⟨0, ?_⟩, fun m ↦ ⟨0, ?_⟩⟩
  · change E.inclA (φ.1.1 (E.projA (E.inclA a))) = E.inclA 0
    simp
  · change E.inclV (φ.1.2 (E.projV (E.inclV m))) = E.inclV 0
    simp

/-- Canonical injective inclusion `oneCocycle (cocycleOfSection E sec).toRep →ₗ[R] derSub E`. -/
noncomputable def oneCocycleToDerSub (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    oneCocycle (cocycleOfSection E sec).toRep →ₗ[R] derSub E where
  toFun φ := ⟨derivationOfOneCocycle E sec φ, derivationOfOneCocycle_mem E sec φ⟩
  map_add' φ ψ := Subtype.ext <| LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ by
      change E.inclA ((φ.1.1 + ψ.1.1) (E.projA x)) =
        E.inclA (φ.1.1 (E.projA x)) + E.inclA (ψ.1.1 (E.projA x))
      simp)
    (LinearMap.ext fun v ↦ by
      change E.inclV ((φ.1.2 + ψ.1.2) (E.projV v)) =
        E.inclV (φ.1.2 (E.projV v)) + E.inclV (ψ.1.2 (E.projV v))
      simp)
  map_smul' c φ := Subtype.ext <| LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ by
      change E.inclA ((c • φ.1.1) (E.projA x)) = c • E.inclA (φ.1.1 (E.projA x))
      simp)
    (LinearMap.ext fun v ↦ by
      change E.inclV ((c • φ.1.2) (E.projV v)) = c • E.inclV (φ.1.2 (E.projV v))
      simp)

@[simp]
theorem oneCocycleToDerSub_toLieDerivation_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : oneCocycle (cocycleOfSection E sec).toRep) (x : E.EAlg) :
    (oneCocycleToDerSub E sec φ).1.toLieDerivation x = E.inclA (φ.1.1 (E.projA x)) := by
  rfl

@[simp]
theorem oneCocycleToDerSub_toLinearMap_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : oneCocycle (cocycleOfSection E sec).toRep) (v : E.EMod) :
    (oneCocycleToDerSub E sec φ).1.toLinearMap v = E.inclV (φ.1.2 (E.projV v)) := by
  rfl

theorem oneCocycleToDerSub_injective (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Function.Injective (oneCocycleToDerSub E sec) := by
  intro φ ψ h
  refine Subtype.ext (Prod.ext (LinearMap.ext fun x ↦ E.inclA_injective ?_)
    (LinearMap.ext fun v ↦ E.inclV_injective ?_))
  · have hx := congrArg (fun d : derSub E ↦ d.1.toLieDerivation (sec.secA x)) h
    simpa only [oneCocycleToDerSub_toLieDerivation_apply, sec.projA_secA] using hx
  · have hv := congrArg (fun d : derSub E ↦ d.1.toLinearMap (sec.secV v)) h
    simpa only [oneCocycleToDerSub_toLinearMap_apply, sec.projV_secV] using hv

/-- The image of `oneCocycleToDerSub` is an abelian subalgebra of `derSub E`. -/
theorem oneCocycleToDerSub_bracket_eq_zero (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ ψ : oneCocycle (cocycleOfSection E sec).toRep) :
    ⁅oneCocycleToDerSub E sec φ, oneCocycleToDerSub E sec ψ⁆ = 0 := by
  refine Subtype.ext <| LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_)
  · simp only [LieSubalgebra.coe_bracket, LieAlgebra.RelRotaBaxter.Derivation.lie_toLieDerivation,
      LieDerivation.lie_apply, oneCocycleToDerSub_toLieDerivation_apply, E.projA_inclA,
      map_zero, sub_self, ZeroMemClass.coe_zero,
      LieAlgebra.RelRotaBaxter.Derivation.zero_toLieDerivation, LieDerivation.zero_apply]
  · simp only [LieSubalgebra.coe_bracket, LieAlgebra.RelRotaBaxter.Derivation.lie_toLinearMap,
      Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, oneCocycleToDerSub_toLinearMap_apply,
      E.projV_inclV, map_zero, sub_self, ZeroMemClass.coe_zero,
      LieAlgebra.RelRotaBaxter.Derivation.zero_toLinearMap, LinearMap.zero_apply]

theorem derInduceHom_oneCocycleToDerSub (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (φ : oneCocycle (cocycleOfSection E sec).toRep) :
    derInduceHom E sec (oneCocycleToDerSub E sec φ) = 0 := by
  refine CompatibleDerivPair.ext (LieAlgebra.RelRotaBaxter.Derivation.ext
    (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_))
    (LinearMap.ext fun a ↦ E.inclA_injective ?_)
    (LinearMap.ext fun m ↦ E.inclV_injective ?_)
  · simp
  · simp
  · simp
  · simp

private lemma oneCocycle_coord_mem (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (d : LieHom.ker (derInduceHom E sec)) :
    (coordBSectionMap E sec d.1, coordMSectionMap E sec d.1) ∈
      oneCocycle (cocycleOfSection E sec).toRep := by
  have hd0 : d12 (cocycleOfSection E sec).toRep
      (coordBSectionMap E sec d.1, coordMSectionMap E sec d.1) = 0 := by
    have hd : derInduceHom E sec d.1 = 0 := LieHom.mem_ker.mp d.2
    rw [d12_coord_eq_cochainTwoDerivAction E sec d.1, hd, cochainTwoDerivAction_zero]
  rw [mem_oneCocycle_iff]
  refine ⟨fun x y ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_⟩
  · have hxy := congrArg (fun c : TwoCochain R A V B M ↦ c.1 x y) hd0
    change (d12 (cocycleOfSection E sec).toRep
      (coordBSectionMap E sec d.1, coordMSectionMap E sec d.1)).1 x y = 0 at hxy
    rw [d12_fst_apply] at hxy
    exact sub_eq_zero.mp hxy
  · have hxv := congrArg (fun c : TwoCochain R A V B M ↦ c.2.1 x v) hd0
    simp only [d12_snd_fst_apply, Prod.snd_zero, Prod.fst_zero, LinearMap.zero_apply] at hxv
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert hxv using 1
    abel
  · have hv := congrArg (fun c : TwoCochain R A V B M ↦ c.2.2 v) hd0
    simp only [d12_snd_snd_apply, Prod.snd_zero, LinearMap.zero_apply] at hv
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert hv using 1
    abel

/-- `R`-linear isomorphism `LieHom.ker (derInduceHom E sec) ≃ₗ[R] Z¹(A, B)` sending `d` to
`(x ↦ sec.coordB (d₁ (secA x)), v ↦ sec.coordM (d₂ (secV v)))`. -/
noncomputable def kerDerInduceEquivOneCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    LieHom.ker (derInduceHom E sec) ≃ₗ[R] oneCocycle (cocycleOfSection E sec).toRep where
  toFun d :=
    ⟨(coordBSectionMap E sec d.1, coordMSectionMap E sec d.1), oneCocycle_coord_mem E sec d⟩
  invFun φ :=
    ⟨oneCocycleToDerSub E sec φ, LieHom.mem_ker.mpr (derInduceHom_oneCocycleToDerSub E sec φ)⟩
  left_inv d := by
    have hd : derInduceHom E sec d.1 = 0 := LieHom.mem_ker.mp d.2
    have hdA : ∀ x : A, E.projA (d.1.1.toLieDerivation (sec.secA x)) = 0 := fun x ↦ by
      have hx := congrArg (fun p : CompatibleDerivPair (cocycleOfSection E sec).toRep ↦
        p.dA.toLieDerivation x) hd
      simpa only [derInduceHom_dA_toLieDerivation_apply, CompatibleDerivPair.zero_dA,
        LieAlgebra.RelRotaBaxter.Derivation.zero_toLieDerivation,
        LieDerivation.zero_apply] using hx
    have hdV : ∀ v : V, E.projV (d.1.1.toLinearMap (sec.secV v)) = 0 := fun v ↦ by
      have hv := congrArg (fun p : CompatibleDerivPair (cocycleOfSection E sec).toRep ↦
        p.dA.toLinearMap v) hd
      simpa only [derInduceHom_dA_toLinearMap_apply, CompatibleDerivPair.zero_dA,
        LieAlgebra.RelRotaBaxter.Derivation.zero_toLinearMap, LinearMap.zero_apply] using hv
    have hdB : ∀ a : B, d.1.1.toLieDerivation (E.inclA a) = 0 := fun a ↦ by
      have ha := congrArg (fun p : CompatibleDerivPair (cocycleOfSection E sec).toRep ↦
        E.inclA (p.dB a)) hd
      simpa only [inclA_derInduceHom_dB, CompatibleDerivPair.zero_dB, LinearMap.zero_apply,
        map_zero] using ha
    have hdM : ∀ m : M, d.1.1.toLinearMap (E.inclV m) = 0 := fun m ↦ by
      have hm := congrArg (fun p : CompatibleDerivPair (cocycleOfSection E sec).toRep ↦
        E.inclV (p.dM m)) hd
      simpa only [inclV_derInduceHom_dM, CompatibleDerivPair.zero_dM, LinearMap.zero_apply,
        map_zero] using hm
    refine Subtype.ext (Subtype.ext (LieAlgebra.RelRotaBaxter.Derivation.ext
      (LieDerivation.ext fun x ↦ ?_) (LinearMap.ext fun v ↦ ?_)))
    · change E.inclA (coordBSectionMap E sec d.1 (E.projA x)) = d.1.1.toLieDerivation x
      rw [coordBSectionMap_apply, sec.inclA_coordB, hdA, map_zero, sub_zero]
      conv_rhs => rw [← sec.inclA_coordB_add_secA x]
      rw [map_add, hdB, zero_add]
    · change E.inclV (coordMSectionMap E sec d.1 (E.projV v)) = d.1.1.toLinearMap v
      rw [coordMSectionMap_apply, sec.inclV_coordM, hdV, map_zero, sub_zero]
      conv_rhs => rw [← sec.inclV_coordM_add_secV v]
      rw [map_add, hdM, zero_add]
  right_inv φ := Subtype.ext <| Prod.ext
    (LinearMap.ext fun x ↦ by simp)
    (LinearMap.ext fun v ↦ by simp)
  map_add' d₁ d₂ := Subtype.ext <| Prod.ext
    (LinearMap.ext fun x ↦ by
      change sec.coordB ((d₁.1 + d₂.1).1.toLieDerivation (sec.secA x)) =
        sec.coordB (d₁.1.1.toLieDerivation (sec.secA x)) +
          sec.coordB (d₂.1.1.toLieDerivation (sec.secA x))
      simp only [show (d₁.1 + d₂.1).1 = d₁.1.1 + d₂.1.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.add_toLieDerivation,
        LieDerivation.add_apply, map_add])
    (LinearMap.ext fun v ↦ by
      change sec.coordM ((d₁.1 + d₂.1).1.toLinearMap (sec.secV v)) =
        sec.coordM (d₁.1.1.toLinearMap (sec.secV v)) +
          sec.coordM (d₂.1.1.toLinearMap (sec.secV v))
      simp only [show (d₁.1 + d₂.1).1 = d₁.1.1 + d₂.1.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.add_toLinearMap, LinearMap.add_apply, map_add])
  map_smul' c d := Subtype.ext <| Prod.ext
    (LinearMap.ext fun x ↦ by
      change sec.coordB ((c • d.1).1.toLieDerivation (sec.secA x)) =
        c • sec.coordB (d.1.1.toLieDerivation (sec.secA x))
      simp only [show (c • d.1).1 = c • d.1.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.smul_toLieDerivation, LieDerivation.smul_apply,
        map_smul])
    (LinearMap.ext fun v ↦ by
      change sec.coordM ((c • d.1).1.toLinearMap (sec.secV v)) =
        c • sec.coordM (d.1.1.toLinearMap (sec.secV v))
      simp only [show (c • d.1).1 = c • d.1.1 from rfl,
        LieAlgebra.RelRotaBaxter.Derivation.smul_toLinearMap, LinearMap.smul_apply, map_smul])

/-- The `R`-linear range of `oneCocycleToDerSub E sec` equals `LieHom.ker (derInduceHom E sec)`.
-/
theorem oneCocycleToDerSub_range_eq_ker (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    LinearMap.range (oneCocycleToDerSub E sec) =
      (LieHom.ker (derInduceHom E sec)).toSubmodule := by
  ext d
  rw [LinearMap.mem_range, LieSubmodule.mem_toSubmodule, LieHom.mem_ker]
  constructor
  · rintro ⟨φ, rfl⟩
    exact derInduceHom_oneCocycleToDerSub E sec φ
  · intro hd
    refine ⟨kerDerInduceEquivOneCocycle E sec ⟨d, LieHom.mem_ker.mpr hd⟩, ?_⟩
    exact congrArg Subtype.val
      ((kerDerInduceEquivOneCocycle E sec).left_inv ⟨d, LieHom.mem_ker.mpr hd⟩)

/-- Exactness of `Z¹(A, B) → Der_B(E) → g(A, B)`. -/
theorem exact_oneCocycleToDerSub_derInduceHom (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Function.Exact (oneCocycleToDerSub E sec) (derInduceHom E sec) := fun d ↦ by
  have h := SetLike.ext_iff.mp (oneCocycleToDerSub_range_eq_ker E sec) d
  simpa only [Set.mem_range, LinearMap.mem_range, LieSubmodule.mem_toSubmodule,
    LieHom.mem_ker] using h.symm

/-- Exactness of the four-term derivation Wells sequence
`0 → Z¹(A, B) → Der_B(E) → g(A, B) → H²(A, B)` for an abelian extension `E` and section `sec`.
-/
theorem deriv_wells_exact_seq (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Function.Injective (oneCocycleToDerSub E sec) ∧
    Function.Exact (oneCocycleToDerSub E sec) (derInduceHom E sec) ∧
    Function.Exact (derInduceHom E sec) (derivWellsMap E sec) :=
  ⟨oneCocycleToDerSub_injective E sec,
   exact_oneCocycleToDerSub_derInduceHom E sec,
   exact_derInduceHom_derivWellsMap E sec⟩

/-- Over any commutative ring `R`, if `A` and `V` are projective `R`-modules, every abelian
extension `E` admits a section yielding the exact derivation Wells sequence
`0 → Z¹(A, B) → Der_B(E) → g(A, B) → H²(A, B)`. -/
theorem deriv_wells_exact_seq_of_projective [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) :
    ∃ sec : ExtensionSection E,
      Function.Injective (oneCocycleToDerSub E sec) ∧
      Function.Exact (oneCocycleToDerSub E sec) (derInduceHom E sec) ∧
      Function.Exact (derInduceHom E sec) (derivWellsMap E sec) :=
  let ⟨sec⟩ := E.exists_section_of_projective
  ⟨sec, deriv_wells_exact_seq E sec⟩

/-- Projective-module characterization of derivation pair inducibility via section existence. -/
theorem isDerivPairInducible_iff_of_projective [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) (dA : LieAlgebra.RelRotaBaxter.Derivation T)
    (dB : Module.End R B) (dM : Module.End R M) :
    IsDerivPairInducible E dA dB dM ↔
      ∃ sec : ExtensionSection E,
        ∃ h : IsCompatibleDerivPair (cocycleOfSection E sec).toRep dA dB dM,
          derivWellsMap E sec (CompatibleDerivPair.ofIsCompatibleDerivPair h) = 0 :=
  ⟨fun hi ↦ let ⟨sec⟩ := E.exists_section_of_projective
    ⟨sec, (isDerivPairInducible_iff E sec dA dB dM).mp hi⟩,
   fun ⟨sec, h⟩ ↦ (isDerivPairInducible_iff E sec dA dB dM).mpr h⟩

end AbelianDerivInducibility

section FieldDerivWells

/-- Over any field `k`, every abelian extension `E` admits a section yielding the exact derivation
Wells sequence `0 → Z¹(A, B) → Der_B(E) → g(A, B) → H²(A, B)`. -/
theorem deriv_wells_exact_seq_of_field {k A V B M : Type*} [Field k]
    [LieRing A] [LieAlgebra k A] [AddCommGroup V] [Module k V] [LieRingModule A V]
    [LieModule k A V]
    [LieRing B] [LieAlgebra k B] [AddCommGroup M] [Module k M] [LieRingModule B M]
    {T : V →ₗ[k] A} {S : M →ₗ[k] B}
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    [IsLieAbelian B] [LieModule.IsTrivial B M]
    (E : NonAbelianExtension T S) :
    ∃ sec : ExtensionSection E,
      Function.Injective (oneCocycleToDerSub E sec) ∧
      Function.Exact (oneCocycleToDerSub E sec) (derInduceHom E sec) ∧
      Function.Exact (derInduceHom E sec) (derivWellsMap E sec) :=
  let ⟨sec⟩ := E.exists_section
  ⟨sec, deriv_wells_exact_seq E sec⟩

end FieldDerivWells

end Papers.arxiv_2404_02752
