module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Counting
public import Papers.arxiv_2407_17796.Decomp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Isotypical Projections and Unique Hyperplane Characters for $B_q(n + 1)$

Formalizes the second half of Section 2 of Srinivasan (`arXiv:2407.17796v1`):
- Additive character duality on $\mathbb{F}_q^n$ (`zmodTraceChar`, `primitiveFieldChar`,
  `dualCharEquiv`).
- Character projections $p(\chi)$ on $\mathbb{C}[B_q(n + 1)]$ (`charProjOp`) and the internal
  direct sum decompositions $\mathbb{C}[B_q^\partial(n + 1)] = \bigoplus_{\chi} W(\chi)$
  (`isInternal_isotypicSubmodule`) and $\mathbb{C}[B_q(n + 1)] = (\mathbb{C}[B_q(n)] \oplus W(0))
  \oplus \bigoplus_{\chi \in \mathcal{N}_q(n)} W(\chi)$ (`top_eq_embed_sup_isotypic`).
- $U_{n+1}$-invariance of $W(\chi)$ (`upOp_mem_isotypicSubmodule`) and $\mathbb{C}[B_q(n)] \oplus
  W(0)$ (`upOp_mem_embed_sup_isotypic_one`).
- Disjointness of supports of $p(\chi)(\widehat{Y})$ and $p(\chi)(\widehat{Z})$
  (`charProjOp_liftHat_disjoint`), stabilizer vanishing (`charProjOp_eq_zero_iff`), equivariance
  (`charProjOp_smul`), basis of $W(\chi, k)$ (`linearIndependent_charProjOp_liftHat`,
  `span_charProjOp_liftHat`), and covering monotonicity (`charProjOp_liftHat_mono`).
- Dimensions $\dim W(0, k) = \binom{n}{k-1}_q$ (`finrank_isotypicLevelSubmodule_one`),
  $\dim W(\chi, k) = \binom{n-1}{k-1}_q$ (`finrank_isotypicLevelSubmodule_nontrivial`), and
  $\dim W(\chi) = G_q(n-1)$ (`finrank_isotypicSubmodule_nontrivial`).
- Unique hyperplane $X(\chi) \in B_q(n, n - 1)$ with $p(\chi)(\widehat{X(\chi)}) \ne 0$
  (`uniqueHyperplaneOfChar`) and multiplicity $q - 1$ (`card_char_with_uniqueHyperplane_eq`).

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Section 2 (lines 668–760):
- Eq.: `isInternal_isotypicSubmodule`.
- Eq.: `top_eq_embed_sup_isotypic`.
- Eq.: `upOp_mem_isotypicSubmodule`.
- Eq.: `upOp_mem_embed_sup_isotypic_one`.
- Theorem 2.4: `finrank_isotypicLevelSubmodule_one`,
  `finrank_isotypicLevelSubmodule_nontrivial`.
- Remark 2.5: `finrank_isotypicSubmodule_nontrivial`.
- Eq.: `charProjOp`.
- Eq.: `charProjOp_liftHat_disjoint`.
- Lemma 2.6: `charProjOp_eq_zero_iff`.
- Theorem 2.7: `charProjOp_smul`, `linearIndependent_charProjOp_liftHat`,
  `span_charProjOp_liftHat`, `charProjOp_liftHat_mono`.
- Lemma 2.8: `card_char_with_uniqueHyperplane_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

private lemma mem_iSup_ne_induction {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : ι → Submodule R M) (i₀ : ι) (p : M → Prop) (hp0 : p 0)
    (hpadd : ∀ x y, p x → p y → p (x + y)) (hpsmul : ∀ (c : R) x, p x → p (c • x))
    (hmem : ∀ i ≠ i₀, ∀ u ∈ S i, p u) {w : M} (hw : w ∈ ⨆ i ≠ i₀, S i) : p w := by
  rw [show (⨆ i ≠ i₀, S i) = Submodule.span R (⋃ i ≠ i₀, (S i : Set M)) by
    simp only [Submodule.span_iUnion, Submodule.span_eq]] at hw
  refine Submodule.span_induction (fun u hu ↦ ?_) hp0 (fun _ _ _ _ ↦ hpadd _ _)
    (fun c _ _ ↦ hpsmul c _) hw
  rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
  rcases Set.mem_iUnion.mp hui with ⟨hne, hui⟩
  exact hmem i hne u hui

section CharacterDuality

variable (F : Type*) [Field F]

/-- Additive character on a finite field $F$ of characteristic $p$ induced by the field trace. -/
noncomputable def zmodTraceChar (p : ℕ) [Fact p.Prime] [CharP F p] : AddChar F ℂ :=
  let _ := ZMod.algebra F p
  (AddChar.zmodChar p
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero).pow_eq_one).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom

private lemma zmodTraceChar_isPrimitive [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    (zmodTraceChar F p).IsPrimitive := by
  let _ := ZMod.algebra F p
  apply AddChar.IsPrimitive.of_ne_one
  have hprimZ := AddChar.zmodChar_primitive_of_primitive_root p
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) F 1
  intro h1
  have ha1 : zmodTraceChar F p a = 1 := by simp [h1]
  exact one_ne_zero ((hprimZ.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F a)).mp ha1 ▸ ha.symm)

/-- A canonical primitive additive character on a finite field $F$. -/
noncomputable def primitiveFieldChar [Finite F] : AddChar F ℂ :=
  have _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  zmodTraceChar F (ringChar F)

lemma primitiveFieldChar_isPrimitive [Finite F] : (primitiveFieldChar F).IsPrimitive :=
  have _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  zmodTraceChar_isPrimitive F (ringChar F)

private lemma star_mul_addChar_self {A : Type*} [AddGroup A] [Finite A]
    (χ : AddChar A ℂ) (a : A) : star (χ a) * χ a = 1 := by
  have _ := Fintype.ofFinite A
  have hpow : χ a ^ Fintype.card A = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖χ a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
    (by rw [← norm_pow, hpow, norm_one])
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

private lemma star_addChar_apply {A : Type*} [AddCommGroup A] [Finite A]
    (χ : AddChar A ℂ) (a : A) : star (χ a) = χ (-a) := by
  rw [AddChar.map_neg_eq_inv]
  exact (inv_eq_of_mul_eq_one_right (by simpa [mul_comm] using star_mul_addChar_self χ a)).symm

/-- Pontryagin duality bijection $\mathbb{F}_q^n \simeq \widehat{\mathbb{F}_q^n}$ via the
standard dot product and `primitiveFieldChar`. -/
noncomputable def dualCharEquiv [Fintype F] (n : ℕ) : (Fin n → F) ≃ AddChar (Fin n → F) ℂ := by
  classical
  let ψ₀ := primitiveFieldChar F
  let Φ : (Fin n → F) →+ AddChar (Fin n → F) ℂ :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ψ₀ (∑ i, v i * w i), map_zero_eq_one' := by simp
          map_add_eq_mul' := fun _ _ ↦ by
            dsimp; simp_rw [mul_add, Finset.sum_add_distrib]; exact ψ₀.map_add_eq_mul _ _ }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; dsimp; simp_rw [add_mul, Finset.sum_add_distrib]
                               exact ψ₀.map_add_eq_mul _ _ }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun v hv ↦ funext fun j ↦ by
    by_contra hj
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp (primitiveFieldChar_isPrimitive F hj)
    have hw := DFunLike.congr_fun hv (Pi.single j x)
    simp only [Φ, AddChar.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hw
    rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm), Pi.single_eq_same] at hw
    exact hx (by simpa [AddChar.mulShift_apply] using hw)
  have hsurj : Function.Surjective Φ := by
    intro χ₀
    by_contra hnot
    let S := insert χ₀ (Finset.univ.image Φ)
    have hli : LinearIndependent ℂ (fun χ : S ↦ (χ.1 : (Fin n → F) → ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc χ₁
      have horth : ∑ a : Fin n → F, star (χ₁.1 a) * (∑ χ : S, c χ * χ.1 a) =
          c χ₁ * (Fintype.card (Fin n → F) : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_eq_single χ₁]
        · simp_rw [fun a ↦ show star (χ₁.1 a) * (c χ₁ * χ₁.1 a) = c χ₁ by
            rw [← mul_assoc, mul_comm (star (χ₁.1 a)) (c χ₁), mul_assoc,
              star_mul_addChar_self χ₁.1 a, mul_one],
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        · intro χ _ hne
          simp_rw [← mul_assoc, mul_comm (star (χ₁.1 _)) (c χ), mul_assoc,
            fun a ↦ show star (χ₁.1 a) * χ.1 a = (χ.1 - χ₁.1) a by
              rw [AddChar.sub_apply, ← star_addChar_apply, mul_comm],
            ← Finset.mul_sum, AddChar.sum_eq_zero_of_ne_one
              (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)), mul_zero]
        · intro hm
          exact absurd (Finset.mem_univ χ₁) hm
      have hca : ∀ a : Fin n → F, ∑ χ : S, c χ * χ.1 a = 0 := fun a ↦ by
        simpa [Finset.sum_apply] using congr_fun hc a
      simp_rw [hca, mul_zero, Finset.sum_const_zero] at horth
      exact (mul_eq_zero.mp horth.symm).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_insert_of_notMem (by simpa using hnot),
      Finset.card_image_of_injective _ hinj, Finset.card_univ] at hcard
    omega
  exact Equiv.ofBijective Φ ⟨hinj, hsurj⟩

/-- Scoped `Fintype` instance on the character group $\widehat{\mathbb{F}_q^n}$. -/
noncomputable scoped instance instFintypeAddCharFin [Fintype F] (n : ℕ) :
    Fintype (AddChar (Fin n → F) ℂ) :=
  Fintype.ofEquiv (Fin n → F) (dualCharEquiv F n)

open scoped Papers.arxiv_2407_17796

private lemma sum_addChar_eq_ite [Fintype F] {n : ℕ} (a : Fin n → F) :
    ∑ χ : AddChar (Fin n → F) ℂ, χ a =
      @ite _ (a = 0) (Classical.propDecidable _) (Fintype.card (Fin n → F) : ℂ) 0 := by
  classical
  split_ifs with ha
  · subst ha; simp [Fintype.card_congr (dualCharEquiv F n).symm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp (primitiveFieldChar_isPrimitive F hj)
    let χ₀ : AddChar (Fin n → F) ℂ :=
      { toFun := fun w ↦ primitiveFieldChar F (x * w j), map_zero_eq_one' := by simp
        map_add_eq_mul' := fun _ _ ↦ by simp [mul_add, AddChar.map_add_eq_mul] }
    refine eq_zero_of_mul_eq_self_left (by simpa [χ₀, AddChar.mulShift_apply, mul_comm] using hx) ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft χ₀) _ _ fun χ ↦ (AddChar.add_apply χ₀ χ a).symm

private lemma card_addChar_annihilating [Fintype F] {n : ℕ} (Z : Submodule F (Fin n → F)) :
    Nat.card {χ : AddChar (Fin n → F) ℂ // ∀ w ∈ Z, χ w = 1} =
      (Fintype.card F) ^ (n - Module.finrank F Z) := by
  classical
  let ψ₀ := primitiveFieldChar F
  let dotLin : (Fin n → F) →ₗ[F] (Z →ₗ[F] F) :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ i, v i * w.1 i
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have heq : ∀ v : Fin n → F,
      (∀ w ∈ Z, (dualCharEquiv F n v) w = 1) ↔ v ∈ LinearMap.ker dotLin := fun v ↦ by
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    refine ⟨fun hv w hw ↦ ?_, fun hv w hw ↦ by
      have h0 : ∑ i, v i * w i = 0 := hv w hw
      change ψ₀ (∑ i, v i * w i) = 1
      rw [h0, AddChar.map_zero_eq_one]⟩
    by_contra hne
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp (primitiveFieldChar_isPrimitive F hne)
    have hvw := hv (x • w) (Z.smul_mem x hw)
    have hval : (dualCharEquiv F n v) (x • w) = ψ₀ ((∑ i, v i * w i) * x) := by
      change ψ₀ (∑ i, v i * (x * w i)) = ψ₀ ((∑ i, v i * w i) * x)
      congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hx (hval ▸ hvw)
  have hsurj : Function.Surjective dotLin := by
    intro f
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Z
    let g := f.comp (Z.projectionOnto W hW)
    refine ⟨fun i ↦ g (Pi.single i 1), ?_⟩
    ext ⟨w, hw⟩
    have hdot : (dotLin fun i ↦ g (Pi.single i 1)) ⟨w, hw⟩ = g w := by
      simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [show w = ∑ i : Fin n, w i • Pi.single i 1 by ext j; simp [Pi.single_apply],
        map_sum]
      simp [mul_comm]
    exact hdot.trans (congr_arg f (Submodule.projectionOnto_apply_left hW ⟨w, hw⟩))
  have hrk := LinearMap.finrank_range_add_finrank_ker dotLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap,
    Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrk
  have hiff : ∀ χ : AddChar (Fin n → F) ℂ,
      (∀ w ∈ Z, χ w = 1) ↔ (dualCharEquiv F n).symm χ ∈ LinearMap.ker dotLin := fun χ ↦ by
    simpa using heq ((dualCharEquiv F n).symm χ)
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquiv (dualCharEquiv F n).symm hiff),
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker dotLin),
    show Module.finrank F (LinearMap.ker dotLin) = n - Module.finrank F Z by omega]

end CharacterDuality

section IsotypicalAndCharProj

variable (F : Type*) [Field F] [Fintype F]

/-- The character projection operator $p(\chi)$ on $\mathbb{C}[B_q(n + 1)]$. -/
noncomputable def charProjOp (n : ℕ) (χ : AddChar (Fin n → F) ℂ) :
    (Submodule F (Fin (n + 1) → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) :=
  (∑ g : UnipotentGroup F n,
    star (χ ((unipotentIso F n).symm g).toAdd) • unipotentVecOp F n g) ∘ₗ partialProjOp F n

lemma charProjOp_def (n : ℕ) (χ : AddChar (Fin n → F) ℂ) :
    charProjOp F n χ =
      (∑ g : UnipotentGroup F n,
        star (χ ((unipotentIso F n).symm g).toAdd) • unipotentVecOp F n g) ∘ₗ
        partialProjOp F n := rfl

lemma charProjOp_apply (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) :
    charProjOp F n χ v =
      ∑ g : UnipotentGroup F n,
        star (χ ((unipotentIso F n).symm g).toAdd) •
          unipotentVecOp F n g (partialProjOp F n v) := by
  simp only [charProjOp, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]

lemma charProjOp_stdVec_partial (n : ℕ) (χ : AddChar (Fin n → F) ℂ) (X : PartialSubspace F n) :
    charProjOp F n χ (stdVec F X.1) =
      ∑ g : UnipotentGroup F n,
        star (χ ((unipotentIso F n).symm g).toAdd) • stdVec F (g • X).1 := by
  have hp := partialProjOp_eq_self F (v := stdVec F X.1)
    fun Y hY ↦ stdVec_apply_of_ne F fun h ↦ X.2 (h ▸ hY)
  simp [charProjOp, hp, unipotentVecOp_stdVec]

lemma charProjOp_mem_isotypicSubmodule (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) : charProjOp F n χ v ∈ isotypicSubmodule F n χ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · simp only [charProjOp_apply]
    refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ fun X hX ↦ ?_
    rw [unipotentVecOp_apply,
      partialProjOp_apply_of_le F _ ((smul_sub_hyperplane_eq F g⁻¹ hX).symm ▸ hX)]
  · simp only [charProjOp_apply, map_sum, map_smul, ← unipotentVecOp_mul, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    change star (χ ((unipotentIso F n).symm g).toAdd) •
        unipotentVecOp F n (h * g) (partialProjOp F n v) =
      χ ((unipotentIso F n).symm h).toAdd • (star (χ ((unipotentIso F n).symm (h * g)).toAdd) •
        unipotentVecOp F n (h * g) (partialProjOp F n v))
    rw [smul_smul]
    congr 1
    rw [iso_symm_toAdd_mul, AddChar.map_add_eq_mul, star_mul', star_addChar_apply,
      ← mul_assoc, mul_comm (χ _), star_mul_addChar_self, one_mul]

lemma charProjOp_eq_card_smul_of_mem {n : ℕ} {χ : AddChar (Fin n → F) ℂ}
    {v : Submodule F (Fin (n + 1) → F) → ℂ} (hv : v ∈ isotypicSubmodule F n χ) :
    charProjOp F n χ v = (Fintype.card (Fin n → F) : ℂ) • v := by
  simp only [charProjOp_apply, partialProjOp_eq_self F hv.1,
    fun g : UnipotentGroup F n ↦ show star (χ ((unipotentIso F n).symm g).toAdd) •
      unipotentVecOp F n g v = v by rw [hv.2 g, smul_smul, star_addChar_apply,
        ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul],
    Finset.sum_const, Finset.card_univ, card_unipotentGroup, Fintype.card_fun, Fintype.card_fin]
  ext X
  simp [nsmul_eq_mul]

omit [Fintype F] in
/-- Internal direct sum decomposition $\mathbb{C}[B_q^\partial(n + 1)] = \bigoplus_{\chi}
W(\chi)$. -/
theorem isInternal_isotypicSubmodule [Finite F] (n : ℕ) :
    DirectSum.IsInternal (fun χ : AddChar (Fin n → F) ℂ ↦
      (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype) := by
  have _ := Fintype.ofFinite F
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hcard_ne : (Fintype.card (Fin n → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro χ₀
    rw [Submodule.disjoint_def]
    intro v hv₀ hvsup
    have h0 := mem_iSup_ne_induction
      (fun χ ↦ (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype) χ₀
      (fun w ↦ charProjOp F n χ₀ w.1 = 0) (by simp)
      (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
      (fun χ hne u hu ↦ by
        have hproj_u : partialProjOp F n u.1 = u.1 := partialProjOp_eq_self F u.2
        change charProjOp F n χ₀ u.1 = 0
        simp only [charProjOp_apply, hproj_u]
        have hsum : (∑ g : UnipotentGroup F n,
            star (χ₀ ((unipotentIso F n).symm g).toAdd) • unipotentVecOp F n g u.1) =
            (∑ a : Fin n → F, (χ - χ₀) a) • u.1 := by
          rw [Finset.sum_smul]
          refine Fintype.sum_equiv
            ((unipotentIso F n).symm.toEquiv.trans Multiplicative.toAdd) _ _ fun g ↦ ?_
          have hug : unipotentVecOp F n g u.1 = χ ((unipotentIso F n).symm g).toAdd • u.1 := hu.2 g
          rw [hug, smul_smul, mul_comm]
          dsimp
          rw [AddChar.sub_apply]
          congr 1
          rw [← star_addChar_apply]
          rfl
        rw [hsum, AddChar.sum_eq_zero_of_ne_one (sub_ne_zero.mpr hne), zero_smul]) hvsup
    have h0' : charProjOp F n χ₀ v.1 = 0 := h0
    have hv₀' : v.1 ∈ isotypicSubmodule F n χ₀ := hv₀
    rw [charProjOp_eq_card_smul_of_mem F hv₀'] at h0'
    exact Subtype.ext ((smul_eq_zero.mp h0').resolve_left hcard_ne)
  · rw [eq_top_iff]
    intro v _
    have hsum : ∑ χ : AddChar (Fin n → F) ℂ, charProjOp F n χ v.1 =
        (Fintype.card (Fin n → F) : ℂ) • v.1 := by
      simp only [charProjOp_apply, partialProjOp_eq_self F v.2]
      rw [Finset.sum_comm, Finset.sum_eq_single 1]
      · ext X
        simp [unipotentVecOp_apply, Fintype.card_congr (dualCharEquiv F n).symm, nsmul_eq_mul]
      · intro g _ hg
        have ha : ((unipotentIso F n).symm g).toAdd ≠ 0 := fun h0 ↦ hg <|
          (unipotentIso F n).symm.injective
            ((Multiplicative.toAdd.injective h0).trans (map_one _).symm)
        have hcol := congr_arg star (sum_addChar_eq_ite F ((unipotentIso F n).symm g).toAdd)
        simp only [ha, ↓reduceIte, star_zero, star_sum] at hcol
        rw [← Finset.sum_smul, hcol, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ 1) hm
    have hv_eq : v = ∑ χ : AddChar (Fin n → F) ℂ,
        (⟨(Fintype.card (Fin n → F) : ℂ)⁻¹ • charProjOp F n χ v.1,
          Submodule.smul_mem _ _ (charProjOp_mem_isotypicSubmodule F n χ v.1).1⟩ :
          partialVecSubmodule F n) := by
      ext X
      rw [Submodule.coe_sum, Finset.sum_apply]
      have h1 := congr_fun hsum X
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← Finset.mul_sum, h1, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun χ _ ↦ Submodule.mem_iSup_of_mem χ
      (Submodule.smul_mem _ _ (charProjOp_mem_isotypicSubmodule F n χ v.1))

omit [Fintype F] in
/-- Decomposition $\mathbb{C}[B_q(n + 1)] = (\mathbb{C}[B_q(n)] \oplus W(0)) \oplus
\bigoplus_{\chi \in \mathcal{N}_q(n)} W(\chi)$. -/
theorem top_eq_embed_sup_isotypic [Finite F] (n : ℕ) :
    (⊤ : Submodule ℂ (Submodule F (Fin (n + 1) → F) → ℂ)) =
      (embedVecSubmodule F n ⊔ isotypicSubmodule F n 1) ⊔
        (⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1) := by
  have htop := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
    (fun χ : AddChar (Fin n → F) ℂ ↦
      (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype)).mp
    (isInternal_isotypicSubmodule F n)).2
  have _ := Fintype.ofFinite F
  classical
  have hpart : partialVecSubmodule F n =
      isotypicSubmodule F n 1 ⊔ ⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1 := by
    refine le_antisymm (fun v hv ↦ ?_) (sup_le (fun _ hv ↦ hv.1) (iSup_le fun _ _ hv ↦ hv.1))
    have hv' : (⟨v, hv⟩ : partialVecSubmodule F n) ∈ (⊤ : Submodule ℂ (partialVecSubmodule F n)) :=
      Submodule.mem_top
    rw [← htop, show (⨆ χ, (isotypicSubmodule F n χ).comap (partialVecSubmodule F n).subtype) =
      Submodule.span ℂ (⋃ χ, ((isotypicSubmodule F n χ).comap
        (partialVecSubmodule F n).subtype : Set (partialVecSubmodule F n))) by
      simp only [Submodule.span_iUnion, Submodule.span_eq]] at hv'
    refine Submodule.span_induction
      (p := fun w _ ↦ w.1 ∈ isotypicSubmodule F n 1 ⊔
        ⨆ χ : NontrivialChar F n, isotypicSubmodule F n χ.1)
      (fun u hu ↦ ?_) (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun c _ _ hx ↦ Submodule.smul_mem _ c hx) hv'
    rcases Set.mem_iUnion.mp hu with ⟨χ, huχ⟩
    by_cases h1 : χ = 1
    · rw [h1] at huχ; exact Submodule.mem_sup_left huχ
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨χ, h1⟩ huχ)
  rw [(isCompl_embedVecSubmodule_partialVecSubmodule F n).codisjoint.eq_top.symm, hpart, sup_assoc]

lemma unipotentVecOp_upOp_comm (n : ℕ) (g : UnipotentGroup F n)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) :
    unipotentVecOp F n g (upOp F (n + 1) v) = upOp F (n + 1) (unipotentVecOp F n g v) := by
  classical
  rw [vec_eq_sum_stdVec F v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp only [map_smul, unipotentVecOp_stdVec, upOp_stdVec, map_sum]
  congr 1
  refine Finset.sum_bij (fun Y _ ↦ g • Y)
    (fun Y hY ↦ by
      rw [mem_geomFilter] at hY ⊢
      exact ⟨Submodule.map_mono hY.1,
        by rw [finrank_unipotent_smul, finrank_unipotent_smul, hY.2]⟩)
    (fun Y₁ _ Y₂ _ heq ↦ inv_smul_smul g Y₁ ▸ inv_smul_smul g Y₂ ▸ congr_arg (g⁻¹ • ·) heq)
    (fun Z hZ ↦ by
      rw [mem_geomFilter] at hZ
      have hle := Submodule.map_mono (f := (unipotentActionLin F n g⁻¹).toLinearMap) hZ.1
      rw [← unipotent_smul_sub_def, ← unipotent_smul_sub_def, inv_smul_smul] at hle
      exact ⟨g⁻¹ • Z, (mem_geomFilter F).mpr ⟨hle,
        by rw [finrank_unipotent_smul, hZ.2, finrank_unipotent_smul]⟩, smul_inv_smul g Z⟩)
    (fun _ _ ↦ rfl)

/-- Invariance of $W(\chi)$ under the up operator $U_{n+1}$. -/
theorem upOp_mem_isotypicSubmodule (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    {v : Submodule F (Fin (n + 1) → F) → ℂ} (hv : v ∈ isotypicSubmodule F n χ) :
    upOp F (n + 1) v ∈ isotypicSubmodule F n χ := by
  classical
  refine ⟨fun Y hY ↦ ?_, fun g ↦ by rw [unipotentVecOp_upOp_comm, hv.2 g, map_smul]⟩
  rw [vec_eq_sum_stdVec F v, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [upOp_stdVec]
  by_cases hX : X ≤ hyperplaneSubmodule F n
  · rw [hv.1 X hX, zero_mul]
  · suffices (∑ Z ∈ geomFilter F (n + 1)
        (fun Z ↦ X ≤ Z ∧ Module.finrank F Z = Module.finrank F X + 1), stdVec F Z) Y = 0 by
      rw [this, mul_zero]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    have hZ' := (mem_geomFilter F).mp hZ
    exact stdVec_apply_of_ne F fun heq ↦ hX (hZ'.1.trans (heq ▸ hY))

/-- Invariance of $\mathbb{C}[B_q(n)] \oplus W(0)$ under the up operator $U_{n+1}$. -/
theorem upOp_mem_embed_sup_isotypic_one (n : ℕ) {v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hv : v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1) :
    upOp F (n + 1) v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 := by
  have hu1_fix : ∀ g : UnipotentGroup F n, ∀ u1 ∈ embedVecSubmodule F n,
      unipotentVecOp F n g u1 = u1 := fun g u1 hu1 ↦ funext fun X ↦ by
    rw [unipotentVecOp_apply]
    by_cases hX : X ≤ hyperplaneSubmodule F n
    · rw [smul_sub_hyperplane_eq F g⁻¹ hX]
    · rw [hu1 X hX, hu1 (g⁻¹ • X) ((smul_not_le_hyperplane_iff F g⁻¹ X).mpr hX)]
  have hfix_iff : ∀ u, u ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 ↔
      ∀ g : UnipotentGroup F n, unipotentVecOp F n g u = u := fun u ↦
    ⟨fun hu g ↦ by
      rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [map_add, hu1_fix g u1 hu1]
      simpa using hu2.2 g,
     fun hfix ↦ by
      obtain ⟨u1, hu1, u2, hu2, hu_eq⟩ := Submodule.mem_sup.mp
        ((isCompl_embedVecSubmodule_partialVecSubmodule F n).codisjoint.eq_top ▸
          (Submodule.mem_top : u ∈ ⊤))
      rw [← hu_eq]
      refine Submodule.mem_sup.mpr ⟨u1, hu1, u2, ⟨hu2, fun g ↦ ?_⟩, rfl⟩
      have htot := hfix g
      rw [← hu_eq, map_add, hu1_fix g u1 hu1] at htot
      simpa using add_left_cancel htot⟩
  rw [hfix_iff] at hv ⊢
  intro g
  rw [unipotentVecOp_upOp_comm, hv g]

/-- Dimension $\dim_{\mathbb{C}} W(0, k) = \binom{n}{k - 1}_q$ for $1 \le k \le n + 1$. -/
theorem finrank_isotypicLevelSubmodule_one {n k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n + 1) :
    Module.finrank ℂ (isotypicLevelSubmodule F n k 1) =
      QAnalogue.qBinom (Fintype.card F) n (k - 1) := by
  classical
  let L : Submodule ℂ (Submodule F (Fin n → F) → ℂ) :=
    { carrier := {v | ∀ Z : Submodule F (Fin n → F), Module.finrank F Z ≠ k - 1 → v Z = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv Z hZ ↦ by simp [hu Z hZ, hv Z hZ]
      smul_mem' := fun _ _ hv Z hZ ↦ by simp [hv Z hZ] }
  have hmap : L.map (thetaOp F n) = isotypicLevelSubmodule F n k 1 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨(range_thetaOp F n).1 ▸ ⟨v, rfl⟩, fun Y hY ↦ ?_⟩
      by_cases hYn : Y ≤ hyperplaneSubmodule F n
      · exact thetaOp_apply_of_le F v hYn
      · rw [thetaOp_apply_of_not_le F v hYn]
        refine hv _ ?_
        have := (finrank_intersectHyperplane F ⟨Y, hYn⟩).1
        have := finrank_partial_pos hYn
        dsimp at *
        omega
    · intro w hw
      obtain ⟨v, rfl⟩ := (range_thetaOp F n).1.symm ▸ hw.1
      refine ⟨v, fun Z hZ ↦ ?_, rfl⟩
      have hd : Module.finrank F (liftHat F n Z) ≠ k := by
        have := finrank_liftHat F n Z
        omega
      have hw0 := hw.2 (liftHat F n Z) hd
      rwa [thetaOp_apply_of_not_le F v (liftHat_not_le_hyperplane F n Z),
        intersectHyperplane_liftHat] at hw0
  let e : (ProjGeomLevel F n (k - 1) → ℂ) ≃ₗ[ℂ] L :=
    { toFun := fun f ↦ ⟨fun Z ↦ if h : Module.finrank F Z = k - 1 then f ⟨Z, h⟩ else 0,
        fun Z hZ ↦ by simp [hZ]⟩
      invFun := fun v Z ↦ v.1 Z.1
      left_inv := fun f ↦ by ext Z; simp [Z.2]
      right_inv := fun v ↦ Subtype.ext <| by
        ext Z; dsimp
        split_ifs with h
        · rfl
        · exact (v.2 Z h).symm
      map_add' := fun _ _ ↦ Subtype.ext (by ext Z; dsimp; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext Z; dsimp; split_ifs <;> simp) }
  rw [← hmap,
    (Submodule.equivMapOfInjective (thetaOp F n) (range_thetaOp F n).2 L).finrank_eq.symm,
    ← e.finrank_eq, Module.finrank_pi, card_projGeomLevel_eq_qBinom]

/-- Disjointness of supports of $p(\chi)(\widehat{Y})$ and $p(\chi)(\widehat{Z})$ for
$Y \ne Z \in B_q(n)$. -/
theorem charProjOp_liftHat_disjoint (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    {Y Z : Submodule F (Fin n → F)} (hYZ : Y ≠ Z) :
    Disjoint (Function.support (charProjOp F n χ (stdVec F (liftHat F n Y))))
      (Function.support (charProjOp F n χ (stdVec F (liftHat F n Z)))) := by
  classical
  rw [Set.disjoint_left]
  intro W hWY hWZ
  change charProjOp F n χ (stdVec F (liftHatPartial F n Y).1) W ≠ 0 at hWY
  change charProjOp F n χ (stdVec F (liftHatPartial F n Z).1) W ≠ 0 at hWZ
  rw [charProjOp_stdVec_partial, Finset.sum_apply] at hWY hWZ
  obtain ⟨g₁, _, hg₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWY
  obtain ⟨g₂, _, hg₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWZ
  simp only [Pi.smul_apply, smul_eq_mul] at hg₁ hg₂
  have hW1 : W = g₁ • liftHat F n Y := by
    by_contra hne
    exact hg₁ (by rw [stdVec_apply_of_ne F (X := (g₁ • liftHatPartial F n Y).1) hne, mul_zero])
  have hW2 : W = g₂ • liftHat F n Z := by
    by_contra hne
    exact hg₂ (by rw [stdVec_apply_of_ne F (X := (g₂ • liftHatPartial F n Z).1) hne, mul_zero])
  exact hYZ
    (((intersectHyperplane_smul F g₁ _).trans (intersectHyperplane_liftHat F n Y)).symm.trans
      (hW1 ▸ hW2 ▸ (intersectHyperplane_smul F g₂ _).trans (intersectHyperplane_liftHat F n Z)))

/-- Equivariance $p(\chi)(h \cdot X) = \overline{\chi(\phi^{-1}(h^{-1}))}\, p(\chi)(X)$ for
$X \in B_q^\partial(n + 1)$ and $h \in H(n + 1, \mathbb{F}_q)$. -/
theorem charProjOp_smul (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    (X : PartialSubspace F n) (h : UnipotentGroup F n) :
    charProjOp F n χ (stdVec F (h • X).1) =
      star (χ ((unipotentIso F n).symm h⁻¹).toAdd) • charProjOp F n χ (stdVec F X.1) := by
  rw [charProjOp_stdVec_partial, charProjOp_stdVec_partial, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  change star (χ ((unipotentIso F n).symm g).toAdd) • stdVec F (g • (h • X)).1 =
    star (χ ((unipotentIso F n).symm h⁻¹).toAdd) •
      (star (χ ((unipotentIso F n).symm (g * h)).toAdd) • stdVec F ((g * h) • X).1)
  rw [← mul_smul, smul_smul, iso_symm_toAdd_mul, iso_symm_toAdd_inv, AddChar.map_add_eq_mul,
    star_mul', star_addChar_apply, star_addChar_apply, star_addChar_apply, neg_neg,
    mul_comm (χ _) (χ _)]
  congr 1
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel_left]

/-- Vanishing criterion: $p(\chi)(X) = 0$ if and only if $\chi$ is nontrivial on the stabilizer
$G_X$. -/
theorem charProjOp_eq_zero_iff (n : ℕ) (χ : AddChar (Fin n → F) ℂ) (X : PartialSubspace F n) :
    charProjOp F n χ (stdVec F X.1) = 0 ↔
      ∃ g ∈ partialStab F n X, χ ((unipotentIso F n).symm g).toAdd ≠ 1 := by
  classical
  have hval : (charProjOp F n χ (stdVec F X.1)) X.1 =
      ∑ g ∈ Finset.univ.filter (· ∈ partialStab F n X),
        star (χ ((unipotentIso F n).symm g).toAdd) := by
    rw [charProjOp_stdVec_partial, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mem_partialStab_iff]
    split_ifs with hg
    · rw [hg, stdVec_apply_self, mul_one]
    · rw [stdVec_apply_of_ne F (fun h ↦ hg (Subtype.ext h.symm)), mul_zero]
  refine ⟨fun h0 ↦ ?_, fun ⟨g₀, hg₀, hne⟩ ↦ ?_⟩
  · by_contra htriv
    push Not at htriv
    have hv := congr_fun h0 X.1
    rw [hval, Pi.zero_apply] at hv
    have hsum : (∑ g ∈ Finset.univ.filter (· ∈ partialStab F n X),
        star (χ ((unipotentIso F n).symm g).toAdd)) = (Nat.card (partialStab F n X) : ℂ) := by
      have hterm : ∀ g ∈ Finset.univ.filter (· ∈ partialStab F n X),
          star (χ ((unipotentIso F n).symm g).toAdd) = 1 := fun g hg ↦ by
        rw [htriv g (Finset.mem_filter.mp hg).2, star_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum] at hv
    exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := partialStab F n X)).ne' hv
  · have hzeroX : (charProjOp F n χ (stdVec F X.1)) X.1 = 0 := by
      rw [hval]
      refine eq_zero_of_mul_eq_self_left
        (fun h1 ↦ hne (star_injective (by simpa using h1))) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun g _ ↦ g₀ * g)
        (fun g hg ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (partialStab F n X).mul_mem hg₀ (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun g hg ↦ ⟨g₀⁻¹ * g, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (partialStab F n X).mul_mem ((partialStab F n X).inv_mem hg₀)
            (Finset.mem_filter.mp hg).2⟩, mul_inv_cancel_left g₀ g⟩)
        (fun g _ ↦ by simp only [iso_symm_toAdd_mul, AddChar.map_add_eq_mul, star_mul']; rfl)
    ext Y
    by_cases hY : ∃ h : UnipotentGroup F n, Y = (h • X).1
    · obtain ⟨h, rfl⟩ := hY
      have hact := congr_fun ((charProjOp_mem_isotypicSubmodule F n χ (stdVec F X.1)).2 h⁻¹) X.1
      rw [unipotentVecOp_apply, inv_inv, ← unipotent_smul_partial_coe,
        Pi.smul_apply, smul_eq_mul] at hact
      rw [hzeroX, mul_zero] at hact
      exact hact
    · push Not at hY
      rw [charProjOp_stdVec_partial, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [stdVec_apply_of_ne F (hY g), mul_zero]

/-- Linear independence of the nonzero projections $p(\chi)(\widehat{Z})$ for
$Z \in B_q(n, k - 1)$. -/
theorem linearIndependent_charProjOp_liftHat (n k : ℕ) (χ : AddChar (Fin n → F) ℂ) :
    LinearIndependent ℂ (fun s : {Z : ProjGeomLevel F n (k - 1) //
      charProjOp F n χ (stdVec F (liftHat F n Z.1)) ≠ 0} ↦
      charProjOp F n χ (stdVec F (liftHat F n s.1.1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc s₀
  obtain ⟨W, hW⟩ := Function.ne_iff.mp s₀.2
  have hsum := congr_fun hc W
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single s₀] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_right hW
  · intro s _ hne
    have hdisj := Set.disjoint_left.mp (charProjOp_liftHat_disjoint F n χ
      (fun heq ↦ hne (Subtype.ext (Subtype.ext heq))))
    have hzero : charProjOp F n χ (stdVec F (liftHat F n s.1.1)) W = 0 := by
      by_contra hne0
      exact hdisj hne0 hW
    rw [hzero, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ s₀) hm

/-- Spanning of $W(\chi, k)$ by $\{p(\chi)(\widehat{Z}) \mid Z \in B_q(n, k - 1),\,
p(\chi)(\widehat{Z}) \ne 0\}$. -/
theorem span_charProjOp_liftHat {n k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n + 1)
    (χ : AddChar (Fin n → F) ℂ) :
    Submodule.span ℂ (Set.range fun s : {Z : ProjGeomLevel F n (k - 1) //
      charProjOp F n χ (stdVec F (liftHat F n Z.1)) ≠ 0} ↦
      charProjOp F n χ (stdVec F (liftHat F n s.1.1))) = isotypicLevelSubmodule F n k χ := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine ⟨charProjOp_mem_isotypicSubmodule F n χ _, fun Y hY ↦ ?_⟩
    change charProjOp F n χ (stdVec F (liftHatPartial F n s.1.1).1) Y = 0
    rw [charProjOp_stdVec_partial, Finset.sum_apply]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hdim : Module.finrank F (g • liftHatPartial F n s.1.1).1 = k := by
      rw [finrank_smul_partialSubspace, liftHatPartial_coe, finrank_liftHat, s.1.2]
      omega
    simp only [Pi.smul_apply, smul_eq_mul,
      stdVec_apply_of_ne F (X := (g • liftHatPartial F n s.1.1).1) (Y := Y)
        (fun heq ↦ hY (heq ▸ hdim)), mul_zero]
  · intro w hw
    have hcard_ne : (Fintype.card (Fin n → F) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [show w = (Fintype.card (Fin n → F) : ℂ)⁻¹ • charProjOp F n χ w by
      rw [charProjOp_eq_card_smul_of_mem F hw.1, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]]
    refine Submodule.smul_mem _ _ ?_
    rw [vec_eq_sum_stdVec F w, map_sum]
    refine Submodule.sum_mem _ fun X _ ↦ ?_
    by_cases hX : X ≤ hyperplaneSubmodule F n
    · rw [hw.1.1 X hX, zero_smul, map_zero]
      exact zero_mem _
    · by_cases hdim : Module.finrank F X = k
      · rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        let Z : ProjGeomLevel F n (k - 1) :=
          ⟨intersectHyperplane F n X, by rw [(finrank_intersectHyperplane F ⟨X, hX⟩).1, hdim]⟩
        have horb : (⟨X, hX⟩ : PartialSubspace F n) ∈
            MulAction.orbit (UnipotentGroup F n) (liftHatPartial F n Z.1) := by
          rw [orbit_partialSubspace_eq_equivClass, mem_partialEquivClass_iff, liftHatPartial_coe,
            intersectHyperplane_liftHat]
        obtain ⟨h, hh⟩ := horb
        have hh' : (h • liftHatPartial F n Z.1).1 = X := congr_arg Subtype.val hh
        rw [← hh', charProjOp_smul]
        refine Submodule.smul_mem _ _ ?_
        change charProjOp F n χ (stdVec F (liftHat F n Z.1)) ∈ _
        by_cases hp0 : charProjOp F n χ (stdVec F (liftHat F n Z.1)) = 0
        · rw [hp0]; exact zero_mem _
        · exact Submodule.subset_span ⟨⟨Z, hp0⟩, rfl⟩
      · rw [hw.2 X hdim, zero_smul, map_zero]
        exact zero_mem _

/-- Downward nonvanishing: if $Y \le X$ and $p(\chi)(\widehat{X}) \ne 0$, then
$p(\chi)(\widehat{Y}) \ne 0$. -/
theorem charProjOp_liftHat_mono (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    {X Y : Submodule F (Fin n → F)} (hYX : Y ≤ X)
    (_hdim : Module.finrank F X = Module.finrank F Y + 1)
    (hX : charProjOp F n χ (stdVec F (liftHat F n X)) ≠ 0) :
    charProjOp F n χ (stdVec F (liftHat F n Y)) ≠ 0 := by
  intro hY
  obtain ⟨g, hg, hne⟩ := (charProjOp_eq_zero_iff F n χ (liftHatPartial F n Y)).mp hY
  exact hX ((charProjOp_eq_zero_iff F n χ (liftHatPartial F n X)).mpr
    ⟨g, partialStab_mono F ((embedSubspace_le_iff_liftHat_le F Y X).mp hYX) hg, hne⟩)

lemma charProjOp_liftHat_ne_zero_iff (n : ℕ) (χ : AddChar (Fin n → F) ℂ)
    (Z : Submodule F (Fin n → F)) :
    charProjOp F n χ (stdVec F (liftHat F n Z)) ≠ 0 ↔ ∀ a ∈ Z, χ a = 1 := by
  change charProjOp F n χ (stdVec F (liftHatPartial F n Z).1) ≠ 0 ↔ ∀ a ∈ Z, χ a = 1
  rw [ne_eq, charProjOp_eq_zero_iff]
  push Not
  exact ⟨fun h a ha ↦ by simpa using h _ ((mem_partialStab_liftHat_iff F Z a).mpr ha),
    fun h g hg ↦ by
      rw [← (unipotentIso F n).apply_symm_apply g] at hg
      exact h _ ((mem_partialStab_liftHat_iff F Z _).mp hg)⟩

omit [Fintype F] in
lemma nontrivialChar_pos_dim {n : ℕ} (χ : NontrivialChar F n) : 1 ≤ n := by
  by_contra hn0
  have hn_eq : n = 0 := by omega
  subst hn_eq
  apply χ.2
  ext a
  rw [Subsingleton.elim a 0, AddChar.map_zero_eq_one, one_apply]

omit [Fintype F] in
private lemma nontrivialChar_eq_of_hyperplane_ann {n : ℕ} (ψ : NontrivialChar F n)
    {Y Z : Submodule F (Fin n → F)} (hY : Module.finrank F Y = n - 1)
    (hvY : ∀ a ∈ Y, ψ.1 a = 1) (hvZ : ∀ a ∈ Z, ψ.1 a = 1) : Z ≤ Y := by
  by_contra hnot
  have hdim_gt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_right fun heq ↦ hnot (le_sup_left.trans heq.symm.le))
  have hle := Submodule.finrank_le (Z ⊔ Y)
  rw [Module.finrank_fin_fun F] at hle
  have hsup_top : Z ⊔ Y = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun F]; omega)
  apply ψ.2
  ext a
  rcases Submodule.mem_sup.mp (hsup_top ▸ trivial : a ∈ Z ⊔ Y) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  rw [AddChar.map_add_eq_mul, hvZ a₁ ha₁, hvY a₂ ha₂, mul_one, one_apply]

private lemma card_nontrivialChar_pred {n : ℕ} (P : AddChar (Fin n → F) ℂ → Prop)
    [DecidablePred P] (h1 : P 1) :
    Fintype.card {χ : AddChar (Fin n → F) ℂ // P χ} =
      Fintype.card {ψ : NontrivialChar F n // P ψ.1} + 1 := by
  classical
  let e : {χ : AddChar (Fin n → F) ℂ // P χ} ≃ {ψ : NontrivialChar F n // P ψ.1} ⊕ Unit :=
    ⟨fun c ↦ if h : c.1 = 1 then Sum.inr () else Sum.inl ⟨⟨c.1, h⟩, c.2⟩,
     fun s ↦ match s with | Sum.inl ψ => ⟨ψ.1.1, ψ.2⟩ | Sum.inr () => ⟨1, h1⟩,
     fun c ↦ by
       dsimp
       split_ifs with h
       · exact Subtype.ext h.symm
       · rfl,
     fun s ↦ by
       rcases s with ψ | ⟨⟩ <;> dsimp <;> split_ifs with h
       · exact absurd h ψ.1.2
       · rfl
       · rfl
       · exact absurd rfl h⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit]

/-- Existence and uniqueness of the hyperplane $X(\chi) \in B_q(n, n - 1)$ with
$p(\chi)(\widehat{X(\chi)}) \ne 0$ for $\chi \in \mathcal{N}_q(n)$. -/
lemma exists_unique_hyperplane_of_char {n : ℕ} (χ : NontrivialChar F n) :
    ∃! Y : Submodule F (Fin n → F), Module.finrank F Y = n - 1 ∧
      charProjOp F n χ.1 (stdVec F (liftHat F n Y)) ≠ 0 := by
  classical
  have hn := nontrivialChar_pos_dim F χ
  have huniq : ∀ (ψ : NontrivialChar F n) (Y₁ Y₂ : Submodule F (Fin n → F)),
      Module.finrank F Y₁ = n - 1 → (∀ a ∈ Y₁, ψ.1 a = 1) →
      Module.finrank F Y₂ = n - 1 → (∀ a ∈ Y₂, ψ.1 a = 1) → Y₁ = Y₂ := fun ψ Y₁ Y₂ h1 hv1 h2 hv2 ↦
    le_antisymm (nontrivialChar_eq_of_hyperplane_ann F ψ h2 hv2 hv1)
      (nontrivialChar_eq_of_hyperplane_ann F ψ h1 hv1 hv2)
  let f : NontrivialChar F n → ℕ := fun ψ ↦
    Fintype.card {Y : ProjGeomLevel F n (n - 1) // ∀ a ∈ Y.1, ψ.1 a = 1}
  have hf_le : ∀ ψ : NontrivialChar F n, f ψ ≤ 1 := fun ψ ↦
    Fintype.card_le_one_iff.mpr fun ⟨Y₁, hY₁⟩ ⟨Y₂, hY₂⟩ ↦
      Subtype.ext (Subtype.ext (huniq ψ Y₁.1 Y₂.1 Y₁.2 hY₁ Y₂.2 hY₂))
  have hsum_eq : ∑ ψ : NontrivialChar F n, f ψ = Fintype.card (NontrivialChar F n) := by
    have hpair : ∑ ψ : NontrivialChar F n, f ψ = ∑ Y : ProjGeomLevel F n (n - 1),
        Fintype.card {ψ : NontrivialChar F n // ∀ a ∈ Y.1, ψ.1 a = 1} := by
      simp_rw [f, Fintype.card_subtype, Finset.card_filter]
      exact Finset.sum_comm
    have hfib : ∀ Y : ProjGeomLevel F n (n - 1),
        Fintype.card {ψ : NontrivialChar F n // ∀ a ∈ Y.1, ψ.1 a = 1} = Fintype.card F - 1 := by
      intro Y
      have hann := card_addChar_annihilating F Y.1
      rw [Nat.card_eq_fintype_card, Y.2, show n - (n - 1) = 1 by omega, pow_one,
        card_nontrivialChar_pred F (fun χ₀ ↦ ∀ a ∈ Y.1, χ₀ a = 1) (fun _ _ ↦ rfl)] at hann
      omega
    have hbinom : QAnalogue.qBinom (Fintype.card F) n (n - 1) * (Fintype.card F - 1) =
        (Fintype.card F) ^ n - 1 := by
      rw [QAnalogue.qBinom_sub_self (Fintype.card F) hn, QAnalogue.qBinom_one_right]
      suffices h : QAnalogue.qInt (Fintype.card F) n * (Fintype.card F - 1) + 1 =
          (Fintype.card F) ^ n by omega
      zify [Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero]
      have hq := QAnalogue.qInt_mul_sub_one (Fintype.card F : ℤ) n
      simp only [QAnalogue.qInt_def, Nat.cast_sum, Nat.cast_pow] at hq ⊢
      linarith
    have hcardN : Fintype.card (NontrivialChar F n) = (Fintype.card F) ^ n - 1 := by
      have htot := Fintype.card_congr (dualCharEquiv F n).symm
      rw [Fintype.card_fun, Fintype.card_fin] at htot
      have hsp := card_nontrivialChar_pred F (n := n) (fun _ ↦ True) trivial
      rw [Fintype.card_subtype_true, Fintype.card_subtype_true, htot] at hsp
      omega
    rw [hpair]
    simp [hfib, card_projGeomLevel_eq_qBinom, hbinom, hcardN]
  have hfχ : f χ = 1 := by
    by_contra hne1
    have hlt := Finset.sum_lt_sum (fun ψ _ ↦ hf_le ψ)
      ⟨χ, Finset.mem_univ χ, lt_of_le_of_ne (hf_le χ) hne1⟩
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨⟨Y, hY⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < f χ)
  exact ⟨Y.1, ⟨Y.2, (charProjOp_liftHat_ne_zero_iff F n χ.1 Y.1).mpr hY⟩,
    fun T ⟨hTdim, hTp⟩ ↦ huniq χ T Y.1 hTdim
      ((charProjOp_liftHat_ne_zero_iff F n χ.1 T).mp hTp) Y.2 hY⟩

/-- The unique hyperplane $X(\chi) \in B_q(n, n - 1)$ with $p(\chi)(\widehat{X(\chi)}) \ne 0$. -/
noncomputable def uniqueHyperplaneOfChar {n : ℕ} (χ : NontrivialChar F n) :
    Submodule F (Fin n → F) := Classical.choose (exists_unique_hyperplane_of_char F χ)

theorem uniqueHyperplaneOfChar_spec {n : ℕ} (χ : NontrivialChar F n) :
    Module.finrank F (uniqueHyperplaneOfChar F χ) = n - 1 ∧
      charProjOp F n χ.1 (stdVec F (liftHat F n (uniqueHyperplaneOfChar F χ))) ≠ 0 ∧
      ∀ Y : Submodule F (Fin n → F), Module.finrank F Y = n - 1 →
        charProjOp F n χ.1 (stdVec F (liftHat F n Y)) ≠ 0 → Y = uniqueHyperplaneOfChar F χ :=
  let h := Classical.choose_spec (exists_unique_hyperplane_of_char F χ)
  ⟨h.1.1, h.1.2, fun Y hY hp ↦ h.2 Y ⟨hY, hp⟩⟩

lemma charProjOp_liftHat_ne_zero_iff_le {n : ℕ} (χ : NontrivialChar F n)
    (Z : Submodule F (Fin n → F)) :
    charProjOp F n χ.1 (stdVec F (liftHat F n Z)) ≠ 0 ↔ Z ≤ uniqueHyperplaneOfChar F χ := by
  have hXχ := uniqueHyperplaneOfChar_spec F χ
  rw [charProjOp_liftHat_ne_zero_iff]
  exact ⟨nontrivialChar_eq_of_hyperplane_ann F χ hXχ.1
    ((charProjOp_liftHat_ne_zero_iff F n χ.1 (uniqueHyperplaneOfChar F χ)).mp hXχ.2.1),
    fun hZ a ha ↦
      ((charProjOp_liftHat_ne_zero_iff F n χ.1 (uniqueHyperplaneOfChar F χ)).mp hXχ.2.1)
        a (hZ ha)⟩

/-- For any hyperplane $Y \in B_q(n, n - 1)$ ($n \ge 1$), there are $q - 1$ nontrivial characters
$\chi \in \mathcal{N}_q(n)$ with $X(\chi) = Y$. -/
theorem card_char_with_uniqueHyperplane_eq {n : ℕ} (hn : 1 ≤ n)
    (Y : Submodule F (Fin n → F)) (hY : Module.finrank F Y = n - 1) :
    Fintype.card {χ : NontrivialChar F n // uniqueHyperplaneOfChar F χ = Y} =
      Fintype.card F - 1 := by
  classical
  have hann := card_addChar_annihilating F Y
  rw [Nat.card_eq_fintype_card, hY, show n - (n - 1) = 1 by omega, pow_one,
    card_nontrivialChar_pred F (fun χ₀ ↦ ∀ a ∈ Y, χ₀ a = 1) (fun _ _ ↦ rfl)] at hann
  have hiff : ∀ χ : NontrivialChar F n,
      uniqueHyperplaneOfChar F χ = Y ↔ ∀ a ∈ Y, χ.1 a = 1 := fun χ ↦
    ⟨fun heq ↦ heq ▸ (charProjOp_liftHat_ne_zero_iff F n χ.1 _).mp
      (uniqueHyperplaneOfChar_spec F χ).2.1,
     fun hall ↦ ((uniqueHyperplaneOfChar_spec F χ).2.2 Y hY
       ((charProjOp_liftHat_ne_zero_iff F n χ.1 Y).mpr hall)).symm⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
  omega

/-- Dimension $\dim_{\mathbb{C}} W(\chi, k) = \binom{n - 1}{k - 1}_q$ for
$\chi \in \mathcal{N}_q(n)$ and $1 \le k \le n + 1$. -/
theorem finrank_isotypicLevelSubmodule_nontrivial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
    (χ : NontrivialChar F n) :
    Module.finrank ℂ (isotypicLevelSubmodule F n k χ.1) =
      QAnalogue.qBinom (Fintype.card F) (n - 1) (k - 1) := by
  classical
  have hn := nontrivialChar_pos_dim F χ
  let Xχ := uniqueHyperplaneOfChar F χ
  have hXχ := uniqueHyperplaneOfChar_spec F χ
  let S := {Z : ProjGeomLevel F n (k - 1) //
    charProjOp F n χ.1 (stdVec F (liftHat F n Z.1)) ≠ 0}
  let v : S → isotypicLevelSubmodule F n k χ.1 := fun s ↦
    ⟨charProjOp F n χ.1 (stdVec F (liftHat F n s.1.1)),
      span_charProjOp_liftHat F hk1 hkn χ.1 ▸ Submodule.subset_span ⟨s, rfl⟩⟩
  have hv_li : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (isotypicLevelSubmodule F n k χ.1).subtype
      (linearIndependent_charProjOp_liftHat F n k χ.1)
  have hv_sp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro w _
    have hw : w.1 ∈ (Submodule.span ℂ (Set.range v)).map
        (isotypicLevelSubmodule F n k χ.1).subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      change w.1 ∈ Submodule.span ℂ
        (Set.range fun s : S ↦ charProjOp F n χ.1 (stdVec F (liftHat F n s.1.1)))
      rw [span_charProjOp_liftHat F hk1 hkn χ.1]
      exact w.2
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw
    exact Subtype.ext huw ▸ hu
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hv_li hv_sp)]
  let eXχ : Xχ ≃ₗ[F] (Fin (n - 1) → F) := LinearEquiv.ofFinrankEq Xχ (Fin (n - 1) → F)
    (by rw [hXχ.1, Module.finrank_fin_fun F])
  have hbij : S ≃ ProjGeomLevel F (n - 1) (k - 1) :=
    ⟨fun Z ↦ ⟨(Z.1.1.comap Xχ.subtype).map eXχ.toLinearMap, by
       have hsub : (Z.1.1.comap Xχ.subtype).map Xχ.subtype = Z.1.1 := by
         rw [Submodule.map_comap_eq, Submodule.range_subtype,
           inf_of_le_right ((charProjOp_liftHat_ne_zero_iff_le F χ Z.1.1).mp Z.2)]
       rw [(Submodule.equivMapOfInjective _ eXχ.injective _).finrank_eq.symm,
         (Submodule.equivMapOfInjective
           Xχ.subtype (Submodule.subtype_injective Xχ) _).finrank_eq, hsub, Z.1.2]⟩,
     fun W ↦ ⟨⟨(W.1.map eXχ.symm.toLinearMap).map Xχ.subtype, by
       rw [(Submodule.equivMapOfInjective
             Xχ.subtype (Submodule.subtype_injective Xχ) _).finrank_eq.symm,
         (Submodule.equivMapOfInjective _ eXχ.symm.injective _).finrank_eq.symm, W.2]⟩,
       (charProjOp_liftHat_ne_zero_iff_le F χ _).mpr (by rintro _ ⟨y, _, rfl⟩; exact y.2)⟩,
     fun Z ↦ Subtype.ext (Subtype.ext (by
       ext x
       simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
         LinearEquiv.coe_coe]
       refine ⟨?_, fun hx ↦ ⟨⟨x, (charProjOp_liftHat_ne_zero_iff_le F χ Z.1.1).mp Z.2 hx⟩,
         ⟨eXχ ⟨x, (charProjOp_liftHat_ne_zero_iff_le F χ Z.1.1).mp Z.2 hx⟩,
           ⟨⟨x, (charProjOp_liftHat_ne_zero_iff_le F χ Z.1.1).mp Z.2 hx⟩, hx, rfl⟩,
           LinearEquiv.symm_apply_apply _ _⟩, rfl⟩⟩
       rintro ⟨z, ⟨z', ⟨w, hw, rfl⟩, hz'⟩, rfl⟩
       rwa [← hz', LinearEquiv.symm_apply_apply])),
     fun W ↦ Subtype.ext (by
       ext y
       simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
         LinearEquiv.coe_coe]
       refine ⟨?_, fun hy ↦
         ⟨eXχ.symm y, ⟨eXχ.symm y, ⟨y, hy, rfl⟩, rfl⟩, LinearEquiv.apply_symm_apply _ y⟩⟩
       rintro ⟨z, ⟨z', ⟨w, hw, rfl⟩, hz'⟩, rfl⟩
       have hz_eq : eXχ.symm w = z := Subtype.ext hz'
       rwa [← hz_eq, LinearEquiv.apply_symm_apply])⟩
  rw [Fintype.card_congr hbij, card_projGeomLevel_eq_qBinom]

/-- Total dimension $\dim_{\mathbb{C}} W(\chi) = G_q(n - 1)$ for $\chi \in \mathcal{N}_q(n)$. -/
theorem finrank_isotypicSubmodule_nontrivial {n : ℕ} (χ : NontrivialChar F n) :
    Module.finrank ℂ (isotypicSubmodule F n χ.1) = galoisNumber F (n - 1) := by
  classical
  have hn := nontrivialChar_pos_dim F χ
  let L := fun k : ℕ ↦ isotypicLevelSubmodule F n (k + 1) χ.1
  have hind : iSupIndep L := by
    rw [iSupIndep_def]
    intro k₀
    rw [Submodule.disjoint_def]
    intro v hv0 hvsup
    have hzero := mem_iSup_ne_induction L k₀
      (fun w ↦ ∀ X : Submodule F (Fin (n + 1) → F), Module.finrank F X = k₀ + 1 → w X = 0)
      (fun _ _ ↦ rfl) (fun x y hx hy X hX ↦ by simp [hx X hX, hy X hX])
      (fun c x hx X hX ↦ by simp [hx X hX])
      (fun k hne u huk X hX ↦ huk.2 X (by omega)) hvsup
    ext X
    by_cases hX : Module.finrank F X = k₀ + 1
    · exact hzero X hX
    · exact hv0.2 X hX
  have hsup : (⨆ k ∈ Finset.range (n + 1), L k) = isotypicSubmodule F n χ.1 := by
    refine le_antisymm (iSup₂_le fun _ _ ↦ inf_le_left) fun v hv ↦ ?_
    let vk (k : ℕ) : Submodule F (Fin (n + 1) → F) → ℂ :=
      fun X ↦ if Module.finrank F X = k + 1 then v X else 0
    have hv_eq : v = ∑ k ∈ Finset.range (n + 1), vk k := by
      ext X
      rw [Finset.sum_apply]
      by_cases hX : X ≤ hyperplaneSubmodule F n
      · rw [hv.1 X hX]
        symm
        exact Finset.sum_eq_zero fun k _ ↦ by simp [vk, hv.1 X hX]
      · have hle : Module.finrank F X ≤ n + 1 := by simpa using Submodule.finrank_le X
        have hpos := finrank_partial_pos hX
        symm
        rw [Finset.sum_eq_single (Module.finrank F X - 1)]
        · simp [vk, Nat.sub_add_cancel hpos]
        · intro k _ hk; simp [vk, show Module.finrank F X ≠ k + 1 by omega]
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    rw [hv_eq]
    refine Submodule.sum_mem _ fun k hk ↦
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk ⟨⟨?_, ?_⟩, ?_⟩)
    · intro X hX; simp [vk, hv.1 X hX]
    · intro g
      ext X
      simp only [unipotentVecOp_apply, vk, finrank_unipotent_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · exact congr_fun (hv.2 g) X
      · simp
    · intro X hX; simp [vk, hX]
  have hfin_range : ∀ m : ℕ, Module.finrank ℂ ↥(⨆ k ∈ Finset.range m, L k) =
      ∑ k ∈ Finset.range m, Module.finrank ℂ (L k) := by
    intro m
    induction m with
    | zero =>
      have hbot : (⨆ k ∈ (∅ : Finset ℕ), L k) = ⊥ := by simp
      rw [Finset.range_zero, Finset.sum_empty, hbot, finrank_bot]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.iSup_insert, sup_comm]
      have hdisj : Disjoint (⨆ k ∈ Finset.range m, L k) (L m) :=
        Disjoint.mono_left (iSup₂_le fun k hk ↦
          le_iSup₂_of_le k (by simp [(Finset.mem_range.mp hk).ne]) le_rfl)
          (iSupIndep_def.mp hind m).symm
      have hfr := Submodule.finrank_sup_add_finrank_inf_eq (⨆ k ∈ Finset.range m, L k) (L m)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hfr
      exact hfr
  rw [← hsup, hfin_range, Finset.sum_range_succ]
  have htop : Module.finrank ℂ (L n) = 0 := by
    dsimp [L]
    rw [finrank_isotypicLevelSubmodule_nontrivial F (by omega) le_rfl χ,
      Nat.add_sub_cancel, QAnalogue.qBinom_eq_zero_of_lt _ (by omega)]
  rw [htop, add_zero, galoisNumber_def, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp [L]
  rw [finrank_isotypicLevelSubmodule_nontrivial F (by omega)
    (by have := Finset.mem_range.mp hi; omega) χ, Nat.add_sub_cancel]

end IsotypicalAndCharProj

end Papers.arxiv_2407_17796
