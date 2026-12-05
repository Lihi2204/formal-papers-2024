module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2406_11436.ModularOrbit
public import Papers.arxiv_2406_11436.Wedderburn

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Equivalence of Galois and Modular Actions and Wedderburn Decomposition over Finite Fields

This module formalizes the equivalence between the geometric Galois group action and the modular
cyclic action over a finite field $\mathbb{F}_q$, the resulting Wedderburn decomposition of
semisimple circulant rings $\mathcal{C}_{\vec{m}/\mathbb{F}_q}$ into explicit finite field
extensions, and the complete worked calculation for $\mathcal{C}_{(5, 5)/\mathbb{F}_2}$.

## Main declarations

- `Papers.arxiv_2406_11436.CirculantRing.isSemisimpleRing_iff_forall_coprime_fintypeCard`,
  `Papers.arxiv_2406_11436.CirculantRing.galoisEquivQSubgroup`,
  `Papers.arxiv_2406_11436.CirculantRing.piZModEquivVanishingSet`,
  `Papers.arxiv_2406_11436.CirculantRing.vanishingSetEquivPiZMod`,
  `Papers.arxiv_2406_11436.CirculantRing.vanishingSetEquivPiZMod_smul`,
  `Papers.arxiv_2406_11436.CirculantRing.exists_ne_vanishingSetEquivPiZMod`: equivalence of
  the geometric Galois action $\alpha_{\vec{m}/\mathbb{F}_q}$ and the modular action
  $\alpha^*_{\vec{m}/\mathbb{F}_q}$ via the Frobenius isomorphism $\iota$ and primitive-root
  coordinate bijection $\gamma$, together with non-canonicity of $\gamma$.
- `Papers.arxiv_2406_11436.orbitCount`,
  `Papers.arxiv_2406_11436.CirculantRing.finiteFieldExtension`,
  `Papers.arxiv_2406_11436.CirculantRing.finiteFieldWedderburnEquiv`,
  `Papers.arxiv_2406_11436.CirculantRing.wedderburn_finiteField`,
  `Papers.arxiv_2406_11436.CirculantRing.finiteField_wedderburn_unedited_counterexample`:
  Wedderburn decomposition of $\mathcal{C}_{\vec{m}/\mathbb{F}_q}$ into explicit finite-field
  simple factors stratified by $\mathrm{Div}_{\vec{m}}$.
- `Papers.arxiv_2406_11436.CirculantRing.workedExample_nu_eta_values`,
  `Papers.arxiv_2406_11436.CirculantRing.workedExample_num_components`,
  `Papers.arxiv_2406_11436.CirculantRing.workedExample_wedderburnEquiv`: worked decomposition
  $\mathcal{C}_{(5, 5)/\mathbb{F}_2} \simeq_{\mathrm{Alg}[\mathbb{F}_2]}
  \mathbb{F}_2 \times (\mathrm{Fin}\, 6 \to \mathbb{F}_{2^4})$.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 903–955 and
  1072–1128):
  - Section 4.3, Theorem 4.6 (`\label{THM:equivalence_group_actions}`, lines 903–950):
    `CirculantRing.isSemisimpleRing_iff_forall_coprime_fintypeCard`,
    `CirculantRing.galoisEquivQSubgroup`, `CirculantRing.galoisEquivQSubgroup_frobenius`,
    `CirculantRing.piZModEquivVanishingSet`, `CirculantRing.vanishingSetEquivPiZMod`,
    `CirculantRing.vanishingSetEquivPiZMod_smul`,
    `CirculantRing.piZModEquivVanishingSet_smul`.
  - Section 4.3, Remark 4.7 (lines 953–955):
    `CirculantRing.exists_ne_vanishingSetEquivPiZMod`.
  - Section 4.4, Theorem 4.13 (`\label{THM:Wedderburn_finite_field}`, lines 1072–1089):
    `orbitCount`, `orbitCount_def`, `CirculantRing.finiteFieldExtension`,
    `CirculantRing.finiteFieldWedderburnEquiv`, `CirculantRing.wedderburn_finiteField`,
    `CirculantRing.finiteField_wedderburn_unedited_counterexample`.
  - Subsection 4.5 (`\label{SUBSECTION:Example}`, lines 1094–1128):
    `CirculantRing.workedExample_nu_eta_values`, `CirculantRing.workedExample_num_components`,
    `CirculantRing.workedExample_wedderburnEquiv`.

## Formalization Notes

- In `arXiv:2406.11436v1`, Section 4.4, Theorem 4.13 (`\label{THM:Wedderburn_finite_field}`,
  lines 1074–1079), the multiplicity $\eta_{\vec{m}/\mathbb{F}_q}(\vec{d})$ is written with
  numerator $\prod_{i=1}^n \varphi(m_i)$ rather than $\prod_{i=1}^n \varphi(m_i / d_i)$ (see
  `CirculantRing.finiteField_wedderburn_unedited_counterexample`, where for $m = (5, 5)$, $q = 2$,
  and $d = (5, 5)$ the true multiplicity of the $\mathbb{F}_2$ factor is $1$, not $16$).
- In Subsection 4.5 (Table 1, lines 1109–1113), the rows for $d = (1, 1)$ and $d = (5, 5)$ swap
  the pairs $(\nu, \eta) = (4, 4)$ and $(\nu, \eta) = (1, 1)$; the true values are verified in
  `CirculantRing.workedExample_nu_eta_values`, and the resulting total component count $7$ and
  decomposition $\mathcal{C}_{(5, 5)/\mathbb{F}_2} \simeq_{\mathrm{Alg}[\mathbb{F}_2]}
  \mathbb{F}_2 \times (\mathrm{Fin}\, 6 \to \mathbb{F}_{2^4})$ match lines 1120–1127.
-/

public section

namespace Papers.arxiv_2406_11436

/-- Multiplicity $\eta_{\vec{m}/\mathbb{F}_q}(\vec{d}) =
\bigl(\prod_{i=1}^n \varphi(m_i / d_i)\bigr) / \mathrm{lcm}_{1 \le i \le n}\,
\mathrm{ord}_{m_i/d_i}(q)$ of the simple factor of degree $\nu_{\vec{m}/\mathbb{F}_q}(\vec{d})$
indexed by $\vec{d} \in \mathrm{Div}_{\vec{m}}$. -/
@[expose] noncomputable def orbitCount {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) : ℕ :=
  (∏ i : Fin n, Nat.totient (m i / d i)) / orbitLength m d q

/-- Definitional unfolding of `Papers.arxiv_2406_11436.orbitCount`. -/
theorem orbitCount_def {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) :
    orbitCount m d q = (∏ i : Fin n, Nat.totient (m i / d i)) / orbitLength m d q := rfl

namespace CirculantRing

open Polynomial

private lemma exists_isPrimitiveRoot_algClosure {k : Type*} [Field k] {a : ℕ} (ha : 0 < a)
    (hak : (a : k) ≠ 0) :
    ∃ ζ : AlgebraicClosure k, IsPrimitiveRoot ζ a := by
  have hak' : (a : AlgebraicClosure k) ≠ 0 := fun h0 ↦
    hak ((algebraMap k (AlgebraicClosure k)).injective (by rw [map_natCast, h0, map_zero]))
  have : NeZero (a : AlgebraicClosure k) := ⟨hak'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic a (AlgebraicClosure k))
    (degree_cyclotomic_pos a (AlgebraicClosure k) ha).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff (n := a) (R := AlgebraicClosure k)).mp hζ⟩

/-! ### Semisimplicity and primitive roots over finite fields -/

section GeneralField

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Given a choice of primitive $m_i$-th roots of unity $\zeta_i \in \overline{k}$ for each $i$,
the explicit bijection $\gamma^{-1} : \prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z} \simeq
\mathcal{V}(\mathfrak{a}_{\vec{m}})$ sending $(x_1, \dots, x_n)$ to
$(\zeta_1^{x_1}, \dots, \zeta_n^{x_n})$. -/
@[expose] noncomputable def piZModEquivVanishingSet (hm : ∀ i : Fin n, 0 < m i)
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i)) :
    (∀ i : Fin n, ZMod (m i)) ≃ vanishingSet k m where
  toFun x := ⟨fun i ↦ ζ i ^ (x i).val, by
    rw [vanishingSet_eq_pi_muSet]
    intro i; rw [mem_muSet_iff, ← pow_mul, mul_comm, pow_mul, (hζ i).pow_eq_one, one_pow]⟩
  invFun v := fun i ↦
    have : NeZero (m i) := ⟨(hm i).ne'⟩
    (((hζ i).eq_pow_of_pow_eq_one (vanishingSet_apply_pow v i)).choose : ZMod (m i))
  left_inv x := by
    ext i
    dsimp only
    have : NeZero (m i) := ⟨(hm i).ne'⟩
    let hex := (hζ i).eq_pow_of_pow_eq_one
      (vanishingSet_apply_pow ⟨fun j ↦ ζ j ^ (x j).val, by
        rw [vanishingSet_eq_pi_muSet]
        intro j; rw [mem_muSet_iff, ← pow_mul, mul_comm, pow_mul, (hζ j).pow_eq_one, one_pow]⟩ i)
    have hpow : ζ i ^ hex.choose = ζ i ^ (x i).val := hex.choose_spec.2
    have heq_nat : hex.choose = (x i).val :=
      (hζ i).pow_inj hex.choose_spec.1 (ZMod.val_lt (x i)) hpow
    change (hex.choose : ZMod (m i)) = x i
    rw [heq_nat, ZMod.natCast_zmod_val]
  right_inv v := by
    ext i
    have : NeZero (m i) := ⟨(hm i).ne'⟩
    have hcast :
        (((hζ i).eq_pow_of_pow_eq_one (vanishingSet_apply_pow v i)).choose : ZMod (m i)).val =
          ((hζ i).eq_pow_of_pow_eq_one (vanishingSet_apply_pow v i)).choose :=
      ZMod.val_natCast_of_lt
        ((hζ i).eq_pow_of_pow_eq_one (vanishingSet_apply_pow v i)).choose_spec.1
    exact (congrArg (ζ i ^ ·) hcast).trans
      ((hζ i).eq_pow_of_pow_eq_one (vanishingSet_apply_pow v i)).choose_spec.2

/-- Given primitive $m_i$-th roots of unity $\zeta_i \in \overline{k}$, the explicit coordinate-wise
discrete logarithm bijection $\gamma : \mathcal{V}(\mathfrak{a}_{\vec{m}}) \simeq
\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$ sending $(\zeta_1^{x_1}, \dots, \zeta_n^{x_n})$ to
$(x_1, \dots, x_n)$. -/
@[expose] noncomputable def vanishingSetEquivPiZMod (hm : ∀ i : Fin n, 0 < m i)
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i)) :
    vanishingSet k m ≃ (∀ i : Fin n, ZMod (m i)) :=
  (piZModEquivVanishingSet hm hζ).symm

@[simp]
theorem piZModEquivVanishingSet_apply (hm : ∀ i : Fin n, 0 < m i)
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i))
    (x : ∀ i : Fin n, ZMod (m i)) (i : Fin n) :
    ((piZModEquivVanishingSet hm hζ x).1 i) = ζ i ^ (x i).val := rfl

end GeneralField

section FiniteFieldSetup

variable {k : Type*} [Field k] [Fintype k] {n : ℕ} {m : Fin n → ℕ}

/-- Over a finite field `k`, `a : ℕ` is coprime to `Fintype.card k` if and only if
`(a : k) ≠ 0`. -/
theorem coprime_fintypeCard_iff_natCast_ne_zero (a : ℕ) :
    a.Coprime (Fintype.card k) ↔ (a : k) ≠ 0 := by
  let p := ringChar k
  obtain ⟨r, hp_prime, hcard⟩ := FiniteField.card k p
  rw [hcard, Nat.coprime_pow_right_iff r.pos, Nat.coprime_comm, hp_prime.coprime_iff_not_dvd,
    ne_eq, CharP.cast_eq_zero_iff k p a]

/-- **Maschke's Criterion over Finite Fields**: for a finite field `k` of cardinality
$q = \text{`Fintype.card k`}$ and positive parameters $m_i$, `CirculantRing k m` is semisimple if
and only if each $m_i$ is coprime to $q$. -/
theorem isSemisimpleRing_iff_forall_coprime_fintypeCard (hm : ∀ i : Fin n, 0 < m i) :
    IsSemisimpleRing (CirculantRing k m) ↔ ∀ i : Fin n, (m i).Coprime (Fintype.card k) := by
  rw [isSemisimpleRing_iff_forall_natCast_ne_zero hm]
  exact forall_congr' fun i ↦ (coprime_fintypeCard_iff_natCast_ne_zero (m i)).symm

/-! ### Equivalence of the geometric Galois action and the modular action -/

private noncomputable def frobCyclotomicExt (m : Fin n → ℕ) :
    cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m :=
  FiniteField.frobeniusAlgEquivOfAlgebraic k (cyclotomicExt k m)

private lemma frobCyclotomicExt_apply (x : cyclotomicExt k m) :
    frobCyclotomicExt (k := k) m x = x ^ Fintype.card k := by
  simp [frobCyclotomicExt]

private lemma frobCyclotomicExt_pow_apply (t : ℕ) (x : cyclotomicExt k m) :
    (frobCyclotomicExt (k := k) m ^ t) x = x ^ Fintype.card k ^ t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_add, pow_one, AlgEquiv.mul_apply, ih, frobCyclotomicExt_apply,
      ← pow_mul, ← Nat.pow_add_one']

private lemma frobCyclotomicExt_pow_eq_one_iff (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k)) (t : ℕ) :
    frobCyclotomicExt (k := k) m ^ t = 1 ↔ (qUnitTuple m (Fintype.card k) hq) ^ t = 1 := by
  have hmk : ∀ i : Fin n, (m i : k) ≠ 0 := fun i ↦
    (coprime_fintypeCard_iff_natCast_ne_zero (m i)).mp (hq i)
  have hqt_pos : 1 ≤ Fintype.card k ^ t := Nat.one_le_pow t (Fintype.card k) Fintype.card_pos
  have hdvd_iff : ∀ i : Fin n,
      m i ∣ Fintype.card k ^ t - 1 ↔ (Fintype.card k : ZMod (m i)) ^ t = 1 := by
    intro i
    have : NeZero (m i) := ⟨(hm i).ne'⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hqt_pos, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  constructor
  · intro hfrob
    ext i
    rw [coe_qUnitTuple_pow_apply, Units.val_one, Pi.one_apply]
    refine (hdvd_iff i).mp ?_
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure (k := k) (hm i) (hmk i)
    let ζL : cyclotomicExt k m := ⟨ζ, subset_cyclotomicExt m i (mem_muSet_iff.mpr hζ.pow_eq_one)⟩
    have hfix : (frobCyclotomicExt (k := k) m ^ t) ζL = ζL := by
      rw [hfrob, AlgEquiv.one_apply]
    have hval : ζ ^ Fintype.card k ^ t = ζ := by
      have := congrArg Subtype.val hfix
      simpa [frobCyclotomicExt_pow_apply] using this
    have hpow_sub : ζ ^ (Fintype.card k ^ t - 1) = 1 := by
      apply mul_right_cancel₀ (hζ.ne_zero (hm i).ne')
      rw [← pow_succ, Nat.sub_add_cancel hqt_pos, one_mul, hval]
    exact hζ.dvd_of_pow_eq_one _ hpow_sub
  · intro hq_pow
    let E : IntermediateField k (cyclotomicExt k m) :=
      { (frobCyclotomicExt (k := k) m ^ t).toAlgHom.equalizer (AlgHom.id k _) with
        inv_mem' := fun x hx ↦ by
          change (frobCyclotomicExt (k := k) m ^ t) x⁻¹ = x⁻¹
          change (frobCyclotomicExt (k := k) m ^ t) x = x at hx
          rw [map_inv₀, hx] }
    have hsub : (⋃ i : Fin n, muSet k (m i)) ⊆
        ((E.map (cyclotomicExt k m).val) : Set (AlgebraicClosure k)) := by
      rintro z ⟨_, ⟨i, rfl⟩, hz⟩
      dsimp only at hz
      have hzL : z ∈ cyclotomicExt k m := subset_cyclotomicExt m i hz
      refine ⟨⟨z, hzL⟩, ?_, rfl⟩
      change (frobCyclotomicExt (k := k) m ^ t) ⟨z, hzL⟩ = ⟨z, hzL⟩
      ext
      simp only [frobCyclotomicExt_pow_apply]
      have hdvd : m i ∣ Fintype.card k ^ t - 1 := (hdvd_iff i).mpr (by
        have hi := congrFun (congrArg Units.val hq_pow) i
        simpa [coe_qUnitTuple_pow_apply] using hi)
      obtain ⟨c, hc⟩ := hdvd
      calc z ^ Fintype.card k ^ t
          = z ^ ((Fintype.card k ^ t - 1) + 1) := by rw [Nat.sub_add_cancel hqt_pos]
        _ = (z ^ m i) ^ c * z := by rw [pow_succ, hc, pow_mul]
        _ = z := by rw [mem_muSet_iff.mp hz, one_pow, one_mul]
    have hadj : cyclotomicExt k m ≤ E.map (cyclotomicExt k m).val := by
      rw (occs := [1]) [cyclotomicExt_def]
      exact IntermediateField.adjoin_le_iff.mpr hsub
    ext ⟨x, hx⟩
    obtain ⟨y, hyE, hyval⟩ := hadj hx
    exact congrArg Subtype.val ((Subtype.ext hyval : y = ⟨x, hx⟩) ▸ hyE)

private lemma orderOf_frobCyclotomicExt_eq_orderOf_qUnitTuple (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k)) :
    orderOf (frobCyclotomicExt (k := k) m) = orderOf (qUnitTuple m (Fintype.card k) hq) :=
  orderOf_eq_orderOf_iff.mpr (frobCyclotomicExt_pow_eq_one_iff hm hq)

private lemma exists_frobCyclotomicExt_pow (hm : ∀ i : Fin n, 0 < m i)
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) :
    ∃ a : ℕ, frobCyclotomicExt (k := k) m ^ a = σ := by
  have : FiniteDimensional k (cyclotomicExt k m) := finiteDimensional_cyclotomicExt hm
  have : Finite (cyclotomicExt k m) := Module.finite_of_finite k
  obtain ⟨a, ha⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k
    (cyclotomicExt k m)).2 σ
  exact ⟨a.1, ha⟩

private lemma exists_frobCyclotomicExt_zpow (hm : ∀ i : Fin n, 0 < m i)
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) :
    ∃ t : ℤ, frobCyclotomicExt (k := k) m ^ t = σ := by
  obtain ⟨a, ha⟩ := exists_frobCyclotomicExt_pow hm σ
  exact ⟨(a : ℤ), by simpa using ha⟩

private lemma frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k)) (t₁ t₂ : ℤ) :
    frobCyclotomicExt (k := k) m ^ t₁ = frobCyclotomicExt (k := k) m ^ t₂ ↔
      qSubgroupGen m (Fintype.card k) hq ^ t₁ = qSubgroupGen m (Fintype.card k) hq ^ t₂ := by
  rw [← mul_inv_eq_one, ← zpow_sub]
  conv_rhs => rw [← mul_inv_eq_one, ← zpow_sub]
  rw [zpow_eq_one_iff_modEq, zpow_eq_one_iff_modEq,
    orderOf_frobCyclotomicExt_eq_orderOf_qUnitTuple hm hq]
  have hord : orderOf (qSubgroupGen m (Fintype.card k) hq) =
      orderOf (qUnitTuple m (Fintype.card k) hq) :=
    (Subgroup.orderOf_coe (qSubgroupGen m (Fintype.card k) hq)).symm
  rw [hord]

/-- Canonical group isomorphism $\iota : \mathrm{Gal}(k_{\vec{m}}/k) \simeq^*
\langle \vec{q} \rangle$ over a finite field `k` of cardinality $q = \text{`Fintype.card k`}$,
sending the Frobenius automorphism $x \mapsto x^q$ to the canonical generator $\vec{q}$. -/
noncomputable def galoisEquivQSubgroup (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k)) :
    (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) ≃* qSubgroup m (Fintype.card k) hq := by
  let φ : (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) →* qSubgroup m (Fintype.card k) hq :=
    { toFun := fun σ ↦
        qSubgroupGen m (Fintype.card k) hq ^ (exists_frobCyclotomicExt_zpow hm σ).choose
      map_one' := by
        let idG : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m := 1
        have hex1 := exists_frobCyclotomicExt_zpow hm idG
        have h0 : frobCyclotomicExt (k := k) m ^ hex1.choose =
            frobCyclotomicExt (k := k) m ^ (0 : ℤ) := by
          rw [hex1.choose_spec, zpow_zero]
        have hq0 :=
          (@frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq k _ _ n m hm hq _ _).mp h0
        change qSubgroupGen m (Fintype.card k) hq ^ hex1.choose = 1
        rw [hq0, zpow_zero]
      map_mul' := fun σ τ ↦ by
        have hmul : frobCyclotomicExt (k := k) m ^
            (exists_frobCyclotomicExt_zpow hm (σ * τ)).choose =
            frobCyclotomicExt (k := k) m ^
              ((exists_frobCyclotomicExt_zpow hm σ).choose +
                (exists_frobCyclotomicExt_zpow hm τ).choose) := by
          rw [zpow_add, (exists_frobCyclotomicExt_zpow hm (σ * τ)).choose_spec,
            (exists_frobCyclotomicExt_zpow hm σ).choose_spec,
            (exists_frobCyclotomicExt_zpow hm τ).choose_spec]
        rw [(frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq hm hq
          (exists_frobCyclotomicExt_zpow hm (σ * τ)).choose
          ((exists_frobCyclotomicExt_zpow hm σ).choose +
            (exists_frobCyclotomicExt_zpow hm τ).choose)).mp hmul, zpow_add] }
  refine MulEquiv.ofBijective φ ⟨fun σ τ hst ↦ ?_, fun u ↦ ?_⟩
  · have hf := (frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq hm hq
      (exists_frobCyclotomicExt_zpow hm σ).choose
      (exists_frobCyclotomicExt_zpow hm τ).choose).mpr hst
    rw [(exists_frobCyclotomicExt_zpow hm σ).choose_spec,
      (exists_frobCyclotomicExt_zpow hm τ).choose_spec] at hf
    exact hf
  · obtain ⟨t, ht⟩ := mem_qSubgroup_iff.mp u.2
    refine ⟨frobCyclotomicExt (k := k) m ^ t, ?_⟩
    have hsame : frobCyclotomicExt (k := k) m ^
        (exists_frobCyclotomicExt_zpow hm (frobCyclotomicExt (k := k) m ^ t)).choose =
        frobCyclotomicExt (k := k) m ^ t := (exists_frobCyclotomicExt_zpow hm _).choose_spec
    change qSubgroupGen m (Fintype.card k) hq ^
        (exists_frobCyclotomicExt_zpow hm (frobCyclotomicExt (k := k) m ^ t)).choose = u
    rw [(frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq hm hq
      (exists_frobCyclotomicExt_zpow hm (frobCyclotomicExt (k := k) m ^ t)).choose t).mp hsame]
    exact Subtype.ext (by rw [Subgroup.coe_zpow, coe_qSubgroupGen, ht])

private theorem galoisEquivQSubgroup_apply (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k))
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) :
    galoisEquivQSubgroup hm hq σ =
      qSubgroupGen m (Fintype.card k) hq ^ (exists_frobCyclotomicExt_zpow hm σ).choose :=
  rfl

/-- `CirculantRing.galoisEquivQSubgroup` maps the Frobenius automorphism $x \mapsto x^q$ on
`cyclotomicExt k m` to `qSubgroupGen m (Fintype.card k) hq`. -/
@[simp]
theorem galoisEquivQSubgroup_frobenius (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k)) :
    galoisEquivQSubgroup hm hq (FiniteField.frobeniusAlgEquivOfAlgebraic k (cyclotomicExt k m)) =
      qSubgroupGen m (Fintype.card k) hq := by
  rw [galoisEquivQSubgroup_apply]
  conv_rhs => rw [← zpow_one (qSubgroupGen m (Fintype.card k) hq)]
  rw [← (frobCyclotomicExt_zpow_eq_iff_qSubgroupGen_zpow_eq hm hq _ (1 : ℤ)),
    (exists_frobCyclotomicExt_zpow hm _).choose_spec, zpow_one]
  rfl

/-- **Equivariance of $\gamma^{-1}$ under $(\iota, \text{id})$**: for every
$\sigma \in \mathrm{Gal}(k_{\vec{m}}/k)$ and $x \in \prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$,
$\gamma^{-1}(\iota(\sigma) \cdot x) = \sigma \cdot \gamma^{-1}(x)$. -/
theorem piZModEquivVanishingSet_smul (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k))
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i))
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (x : ∀ i : Fin n, ZMod (m i)) :
    piZModEquivVanishingSet hm hζ (galoisEquivQSubgroup hm hq σ • x) =
      σ • piZModEquivVanishingSet hm hζ x := by
  obtain ⟨a, rfl⟩ := exists_frobCyclotomicExt_pow hm σ
  have hι : galoisEquivQSubgroup hm hq (frobCyclotomicExt (k := k) m ^ a) =
      qSubgroupGen m (Fintype.card k) hq ^ a := by
    rw [map_pow]; congr 1; exact galoisEquivQSubgroup_frobenius hm hq
  rw [hι]
  ext i
  have : NeZero (m i) := ⟨(hm i).ne'⟩
  rw [piZModEquivVanishingSet_apply, qSubgroupGen_pow_smul_apply, smul_vanishingSet_coe_apply]
  change ζ i ^ ((x i * (Fintype.card k : ZMod (m i)) ^ a).val) =
    ((frobCyclotomicExt (k := k) m ^ a) (vanishingCoord (piZModEquivVanishingSet hm hζ x) i) :
      AlgebraicClosure k)
  rw [frobCyclotomicExt_pow_apply]
  change ζ i ^ ((x i * (Fintype.card k : ZMod (m i)) ^ a).val) =
    (vanishingCoord (piZModEquivVanishingSet hm hζ x) i : AlgebraicClosure k) ^
      Fintype.card k ^ a
  rw [coe_vanishingCoord, piZModEquivVanishingSet_apply, ← pow_mul]
  have hmod : (x i * (Fintype.card k : ZMod (m i)) ^ a).val =
      ((x i).val * Fintype.card k ^ a) % m i := by
    rw [← Nat.cast_pow, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  rw [hmod]
  conv_rhs => rw [← Nat.div_add_mod ((x i).val * Fintype.card k ^ a) (m i)]
  rw [pow_add, pow_mul, (hζ i).pow_eq_one, one_pow, one_mul]

/-- **Equivalence of Geometric and Modular Group Actions**: over a finite field `k` of
cardinality $q = \text{`Fintype.card k`}$, the canonical isomorphism
$\iota : \mathrm{Gal}(k_{\vec{m}}/k) \simeq^* \langle \vec{q} \rangle$ and the primitive-root
bijection $\gamma : \mathcal{V}(\mathfrak{a}_{\vec{m}}) \simeq
\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$ intertwine the geometric Galois action
$\alpha_{\vec{m}/k}$ and the modular group action $\alpha^*_{\vec{m}/k}$:
$\gamma(\sigma \cdot \mathbf{x}) = \iota(\sigma) \cdot \gamma(\mathbf{x})$. -/
theorem vanishingSetEquivPiZMod_smul (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k))
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i))
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (v : vanishingSet k m) :
    vanishingSetEquivPiZMod hm hζ (σ • v) =
      galoisEquivQSubgroup hm hq σ • vanishingSetEquivPiZMod hm hζ v := by
  apply (piZModEquivVanishingSet hm hζ).injective
  have hl : piZModEquivVanishingSet hm hζ (vanishingSetEquivPiZMod hm hζ (σ • v)) = σ • v :=
    (piZModEquivVanishingSet hm hζ).apply_symm_apply (σ • v)
  rw [hl, piZModEquivVanishingSet_smul hm hq hζ]
  congr 1
  exact ((piZModEquivVanishingSet hm hζ).apply_symm_apply v).symm

end FiniteFieldSetup

/-- **Non-canonicity of $\gamma$**: over $k = \mathbb{F}_2$ with $n = 1$ and $\vec{m} = (3)$,
choosing different primitive $3$-rd roots of unity $\zeta_1 \ne \zeta_2$ produces distinct
equivariant bijections $\gamma_1 \ne \gamma_2 : \mathcal{V}(\mathfrak{a}_{(3)}) \simeq
\mathrm{Fin}\, 1 \to \mathbb{Z}/3\mathbb{Z}$. -/
theorem exists_ne_vanishingSetEquivPiZMod :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let hm : ∀ i : Fin 1, 0 < (![3] : Fin 1 → ℕ) i := by decide
    ∃ (ζ₁ ζ₂ : Fin 1 → AlgebraicClosure (ZMod 2))
      (hζ₁ : ∀ i : Fin 1, IsPrimitiveRoot (ζ₁ i) (![3] i))
      (hζ₂ : ∀ i : Fin 1, IsPrimitiveRoot (ζ₂ i) (![3] i)),
      vanishingSetEquivPiZMod hm hζ₁ ≠ vanishingSetEquivPiZMod hm hζ₂ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hm : ∀ i : Fin 1, 0 < (![3] : Fin 1 → ℕ) i := by decide
  have h3_ne : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_algClosure (k := ZMod 2) (by decide : 0 < 3) h3_ne
  have hz2 : IsPrimitiveRoot (z ^ 2) 3 := hz.pow_of_coprime 2 (by decide)
  let ζ₁ : Fin 1 → AlgebraicClosure (ZMod 2) := fun _ ↦ z
  let ζ₂ : Fin 1 → AlgebraicClosure (ZMod 2) := fun _ ↦ z ^ 2
  have hζ₁ : ∀ i : Fin 1, IsPrimitiveRoot (ζ₁ i) (![3] i) := fun i ↦ by fin_cases i; exact hz
  have hζ₂ : ∀ i : Fin 1, IsPrimitiveRoot (ζ₂ i) (![3] i) := fun i ↦ by fin_cases i; exact hz2
  refine ⟨ζ₁, ζ₂, hζ₁, hζ₂, fun heq ↦ ?_⟩
  let x : ∀ i : Fin 1, ZMod (![3] i) := fun _ ↦ 1
  have h1 := congrArg (fun e ↦ e.symm x) heq
  have h0 := congrFun (congrArg Subtype.val h1) 0
  simp only [vanishingSetEquivPiZMod, Equiv.symm_symm, piZModEquivVanishingSet_apply, x,
    ζ₁, ζ₂] at h0
  change z ^ (1 : ZMod 3).val = (z ^ 2) ^ (1 : ZMod 3).val at h0
  simp only [ZMod.val_one, pow_one] at h0
  have hne : z ≠ z ^ 2 := by
    intro hzz
    have h1' : z ^ 1 = z ^ 2 := by simpa using hzz
    have h12 : 1 = 2 := hz.pow_inj (by decide) (by decide) h1'
    omega
  exact hne h0

/-! ### Wedderburn decomposition over finite fields -/

/-- Canonical finite-field extension of `k` (of prime characteristic `p`) of positive degree `ν`,
wrapping `FiniteField.Extension k p ν`. -/
noncomputable abbrev finiteFieldExtension (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (ν : ℕ) (_ : 0 < ν) : Type :=
  FiniteField.Extension k p ν

noncomputable instance instAlgebraFiniteFieldExtension (k : Type*) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (ν : ℕ) (hν : 0 < ν) :
    Algebra k (finiteFieldExtension k p ν hν) :=
  have : NeZero ν := ⟨hν.ne'⟩
  inferInstance

section FiniteFieldWedderburn

variable {k : Type*} [Field k] [Fintype k] {n : ℕ} {m : Fin n → ℕ}

private lemma orbit_equiv_and_card_of_galoisEquiv (hm : ∀ i : Fin n, 0 < m i)
    (hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k))
    {ζ : Fin n → AlgebraicClosure k} (hζ : ∀ i : Fin n, IsPrimitiveRoot (ζ i) (m i)) :
    ∃ (e : MulAction.orbitRel.Quotient (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
        (vanishingSet k m) ≃
      MulAction.orbitRel.Quotient (qSubgroup m (Fintype.card k) hq)
        (∀ i : Fin n, ZMod (m i))),
      (∀ v : vanishingSet k m, e ⟦v⟧ = ⟦vanishingSetEquivPiZMod hm hζ v⟧) ∧
      ∀ v : vanishingSet k m,
        Nat.card (MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) v) =
          Nat.card (MulAction.orbit (qSubgroup m (Fintype.card k) hq)
            (vanishingSetEquivPiZMod hm hζ v)) := by
  let G := cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m
  let H := qSubgroup m (Fintype.card k) hq
  let ι := galoisEquivQSubgroup hm hq
  let γ := vanishingSetEquivPiZMod hm hζ
  have horb_bij : ∀ v : vanishingSet k m,
      Set.BijOn γ (MulAction.orbit G v) (MulAction.orbit H (γ v)) := by
    intro v
    refine ⟨?_, γ.injective.injOn, ?_⟩
    · rintro _ ⟨σ, rfl⟩
      rw [vanishingSetEquivPiZMod_smul hm hq hζ]
      exact ⟨ι σ, rfl⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨σ, rfl⟩ := ι.surjective u
      exact ⟨σ • v, ⟨σ, rfl⟩, vanishingSetEquivPiZMod_smul hm hq hζ σ v⟩
  refine ⟨Equiv.ofBijective (Quotient.map' γ fun v₁ v₂ h ↦ ?_) ⟨?_, ?_⟩,
    fun _ ↦ rfl, fun v ↦ Nat.card_congr (horb_bij v).equiv⟩
  · rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h ⊢
    obtain ⟨σ, rfl⟩ := h
    exact ⟨ι σ, (vanishingSetEquivPiZMod_smul hm hq hζ σ v₂).symm⟩
  · rintro ⟨v₁⟩ ⟨v₂⟩ hq_eq
    have hq_eq' : (⟦γ v₁⟧ : MulAction.orbitRel.Quotient H (∀ i, ZMod (m i))) = ⟦γ v₂⟧ := hq_eq
    obtain ⟨u, hu⟩ :=
      MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hq_eq'))
    obtain ⟨σ, rfl⟩ := ι.surjective u
    apply Quotient.sound
    change MulAction.orbitRel G (vanishingSet k m) v₁ v₂
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨σ, γ.injective ?_⟩
    rw [vanishingSetEquivPiZMod_smul hm hq hζ, hu]
  · rintro ⟨x⟩
    refine ⟨⟦γ.symm x⟧, ?_⟩
    change ⟦γ (γ.symm x)⟧ = ⟦x⟧
    rw [γ.apply_symm_apply]

/-- **Wedderburn Decomposition over Finite Fields**: for a finite field `k` of characteristic `p`
and cardinality $q = \text{`Fintype.card k`}$ and a semisimple circulant ring `CirculantRing k m`
with positive parameters $m_i$, `CirculantRing k m` decomposes as a $k$-algebra into the product
across $d \in \mathrm{Div}_{\vec{m}}$ of $\eta_{\vec{m}/k}(d)$ copies of the
degree-$\nu_{\vec{m}/k}(d)$ finite field extension
`CirculantRing.finiteFieldExtension k p (orbitLength m d q)`. -/
noncomputable def finiteFieldWedderburnEquiv (p : ℕ) [Fact p.Prime] [CharP k p]
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)] :
    CirculantRing k m ≃ₐ[k]
      ∀ d : divisorTuples m,
        Fin (orbitCount m d.1 (Fintype.card k)) →
          finiteFieldExtension k p (orbitLength m d.1 (Fintype.card k))
            (orbitLength_pos d.2
              ((isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mp ‹_›)) := by
  classical
  have hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k) :=
    (isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mp ‹_›
  have hmk : ∀ i : Fin n, (m i : k) ≠ 0 :=
    (isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_›
  choose ζ hζ using fun i : Fin n ↦ exists_isPrimitiveRoot_algClosure (k := k) (hm i) (hmk i)
  let G := cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m
  let H := qSubgroup m (Fintype.card k) hq
  let γ := vanishingSetEquivPiZMod hm hζ
  let S := (exists_isOrbitTransversal k m).choose
  have hS : IsOrbitTransversal k m S := (exists_isOrbitTransversal k m).choose_spec
  let eQ := (orbit_equiv_and_card_of_galoisEquiv hm hq hζ).choose
  have he_apply := (orbit_equiv_and_card_of_galoisEquiv hm hq hζ).choose_spec.1
  have horb_card := (orbit_equiv_and_card_of_galoisEquiv hm hq hζ).choose_spec.2
  have hS_bij : Set.BijOn (Quotient.mk (MulAction.orbitRel G (vanishingSet k m))) S Set.univ := by
    rw [← isOrbitTransversal_def]; exact hS
  let hS_equiv : S ≃ MulAction.orbitRel.Quotient G (vanishingSet k m) :=
    hS_bij.equiv.trans (Equiv.Set.univ _)
  have hfin_stratum : ∀ d : divisorTuples m, Finite (gcdStratum m d.1) := fun d ↦ by
    have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
    infer_instance
  let hSigma_equiv :
      (Σ d : divisorTuples m, Fin (orbitCount m d.1 (Fintype.card k))) ≃ S :=
    (Equiv.sigmaCongrRight fun d : divisorTuples m ↦
      let _ := hfin_stratum d
      (Finite.equivFinOfCardEq (by
        rw [natCard_orbits_gcdStratum hm d.2 hq, orbitCount_def])).symm).trans
      ((sigmaOrbitsGcdStratumEquivOrbits hm hq).trans (eQ.symm.trans hS_equiv.symm))
  have hdeg : ∀ (d : divisorTuples m) (j : Fin (orbitCount m d.1 (Fintype.card k))),
      Module.finrank k (pointField k (hSigma_equiv ⟨d, j⟩).1) =
        orbitLength m d.1 (Fintype.card k) := by
    intro d j
    let s := hSigma_equiv ⟨d, j⟩
    rw [finrank_pointField_eq_natCard_orbit hm s.1, horb_card s.1]
    let _ := hfin_stratum d
    let q_loc := (Finite.equivFinOfCardEq (by
      rw [natCard_orbits_gcdStratum hm d.2 hq, orbitCount_def])).symm j
    obtain ⟨x, hx⟩ := Quotient.exists_rep q_loc
    have hq_eq : (⟦γ s.1⟧ : MulAction.orbitRel.Quotient H (∀ i, ZMod (m i))) =
        ⟦(x : ∀ i, ZMod (m i))⟧ := by
      have hs1 : hS_equiv s = Quotient.mk (MulAction.orbitRel G (vanishingSet k m)) s.1 := rfl
      have he1 : eQ (Quotient.mk (MulAction.orbitRel G (vanishingSet k m)) s.1) = ⟦γ s.1⟧ :=
        he_apply s.1
      have h1 : eQ (hS_equiv s) = sigmaOrbitsGcdStratumEquivOrbits hm hq ⟨d, q_loc⟩ := by
        dsimp only [s, hSigma_equiv, q_loc, Equiv.trans_apply]
        rw [hS_equiv.apply_symm_apply, eQ.apply_symm_apply, Equiv.sigmaCongrRight_apply]
      rw [← he1, ← hs1, h1, ← hx, sigmaOrbitsGcdStratumEquivOrbits_mk]
    have horb_eq : MulAction.orbit H (γ s.1) = MulAction.orbit H (x : ∀ i, ZMod (m i)) :=
      MulAction.orbit_eq_iff.mpr (MulAction.orbitRel_apply.mp (Quotient.exact hq_eq))
    rw [horb_eq]
    exact natCard_orbit_gcdStratum hm d.2 hq x
  let e1 : CirculantRing k m ≃ₐ[k]
      ∀ p_idx : Σ d : divisorTuples m, Fin (orbitCount m d.1 (Fintype.card k)),
        pointField k (hSigma_equiv p_idx).1 :=
    (wedderburnEquiv hm hS).trans (AlgEquiv.piCongrLeft' k
      (fun s : S ↦ pointField k s.1) hSigma_equiv.symm)
  let e2 : (∀ p_idx : Σ d : divisorTuples m, Fin (orbitCount m d.1 (Fintype.card k)),
        pointField k (hSigma_equiv p_idx).1) ≃ₐ[k]
      ∀ d : divisorTuples m,
        Fin (orbitCount m d.1 (Fintype.card k)) →
          finiteFieldExtension k p (orbitLength m d.1 (Fintype.card k))
            (orbitLength_pos d.2 hq) :=
    { toFun := fun f d j ↦
        have : NeZero (orbitLength m d.1 (Fintype.card k)) := ⟨(orbitLength_pos d.2 hq).ne'⟩
        FiniteField.algEquivExtension k p (orbitLength m d.1 (Fintype.card k))
          (pointField k (hSigma_equiv ⟨d, j⟩).1) (hdeg d j) (f ⟨d, j⟩)
      invFun := fun g p_idx ↦
        have : NeZero (orbitLength m p_idx.1.1 (Fintype.card k)) :=
          ⟨(orbitLength_pos p_idx.1.2 hq).ne'⟩
        (FiniteField.algEquivExtension k p (orbitLength m p_idx.1.1 (Fintype.card k))
          (pointField k (hSigma_equiv p_idx).1) (hdeg p_idx.1 p_idx.2)).symm (g p_idx.1 p_idx.2)
      left_inv := fun f ↦ funext fun ⟨d, j⟩ ↦ by simp
      right_inv := fun g ↦ funext fun d ↦ funext fun j ↦ by simp
      map_mul' := fun f₁ f₂ ↦ funext fun d ↦ funext fun j ↦ by simp
      map_add' := fun f₁ f₂ ↦ funext fun d ↦ funext fun j ↦ by simp
      commutes' := fun c ↦ funext fun d ↦ funext fun j ↦ by simp }
  exact e1.trans e2

/-- **Wedderburn Decomposition Theorem over Finite Fields**: over a finite field `k` of
characteristic `p` and cardinality $q = \text{`Fintype.card k`}$, a semisimple circulant ring
`CirculantRing k m` with positive parameters $m_i$ is $k$-algebra isomorphic to the direct
product over $d \in \mathrm{Div}_{\vec{m}}$ of $\eta_{\vec{m}/k}(d)$ copies of the extension
field of degree $\nu_{\vec{m}/k}(d)$ and cardinality $q^{\nu_{\vec{m}/k}(d)}$ over `k`. -/
theorem wedderburn_finiteField (p : ℕ) [Fact p.Prime] [CharP k p]
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)] :
    Nonempty (CirculantRing k m ≃ₐ[k]
      ∀ d : divisorTuples m,
        Fin (orbitCount m d.1 (Fintype.card k)) →
          finiteFieldExtension k p (orbitLength m d.1 (Fintype.card k))
            (orbitLength_pos d.2
              ((isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mp ‹_›))) ∧
    (∀ d : divisorTuples m,
      have : NeZero (orbitLength m d.1 (Fintype.card k)) :=
        ⟨(orbitLength_pos d.2 ((isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mp ‹_›)).ne'⟩
      Module.finrank k (FiniteField.Extension k p (orbitLength m d.1 (Fintype.card k))) =
        orbitLength m d.1 (Fintype.card k) ∧
      Nat.card (FiniteField.Extension k p (orbitLength m d.1 (Fintype.card k))) =
        Fintype.card k ^ orbitLength m d.1 (Fintype.card k)) := by
  have hq : ∀ i : Fin n, (m i).Coprime (Fintype.card k) :=
    (isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mp ‹_›
  refine ⟨⟨finiteFieldWedderburnEquiv p hm⟩, fun d ↦ ?_⟩
  have : NeZero (orbitLength m d.1 (Fintype.card k)) := ⟨(orbitLength_pos d.2 hq).ne'⟩
  exact ⟨FiniteField.finrank_extension k p _,
    (FiniteField.natCard_extension k p _).trans (by rw [Fintype.card_eq_nat_card])⟩

end FiniteFieldWedderburn

/-- Standing-assumption check at $k = \mathbb{F}_2$, $\vec{m} = (5, 5)$, $\vec{d} = (5, 5)$: the
true multiplicity $\eta_{(5, 5)/\mathbb{F}_2}(5, 5)$ of the $\mathbb{F}_2$ factor is $1$, whereas
the unedited formula $\bigl(\prod_{i=1}^2 \varphi(m_i)\bigr) / \nu_{(5, 5)/\mathbb{F}_2}(5, 5)$
evaluates to $16 \ne 1$. -/
theorem finiteField_wedderburn_unedited_counterexample :
    orbitCount ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 1 ∧
      (∏ i : Fin 2, Nat.totient (![5, 5] i)) /
        orbitLength ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 16 := by
  have hcop : ∀ i : Fin 2, (![5, 5] i).Coprime (Fintype.card (ZMod 2)) := by
    intro i; fin_cases i <;> decide
  have hm : ∀ i : Fin 2, 0 < (![5, 5] i) := by intro i; fin_cases i <;> decide
  have hd : ![5, 5] ∈ divisorTuples ![5, 5] := by
    rw [mem_divisorTuples_iff]; intro i; fin_cases i <;> decide
  rw [orbitCount_def, ← natCard_orbits_gcdStratum hm hd hcop]
  exact ⟨local_orbit_count_unedited_counterexample.1,
    local_orbit_count_unedited_counterexample.2.2⟩

/-! ### Worked example: $\mathcal{C}_{(5, 5)/\mathbb{F}_2}$ -/

private theorem orderOf_two_mod_one_ex : orderOf (2 : ZMod 1) = 1 :=
  Subsingleton.orderOf_eq (2 : ZMod 1)

private theorem orderOf_two_mod_five_ex : orderOf (2 : ZMod 5) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 4) (by decide) ?_
  intro p hp hdvd
  have hp2 : p = 2 := by
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · rfl
    · exfalso; revert hdvd; decide
    · exfalso; revert hp; decide
  subst hp2
  decide

private theorem orbitLength_five_five_two_ex (a b : ℕ) :
    orbitLength ![5, 5] ![a, b] 2 =
      Nat.lcm (orderOf (2 : ZMod (5 / a))) (orderOf (2 : ZMod (5 / b))) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [orbitLength_def, huniv, Finset.lcm_insert, Finset.lcm_singleton]
  change Nat.lcm (orderOf ((2 : ℕ) : ZMod (5 / a)))
    (normalize (orderOf ((2 : ℕ) : ZMod (5 / b)))) = _
  simp only [normalize_eq, Nat.cast_ofNat]

private theorem divisorTuples_five_five_eq_ex :
    divisorTuples ![5, 5] = {![1, 1], ![1, 5], ![5, 1], ![5, 5]} := by
  have hdiv5 : (5 : ℕ).divisors = {1, 5} := Nat.Prime.divisors (by decide)
  ext d
  simp only [mem_divisorTuples_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hdiv5, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · left; ext i; fin_cases i <;> simp [*]
    · right; left; ext i; fin_cases i <;> simp [*]
    · right; right; left; ext i; fin_cases i <;> simp [*]
    · right; right; right; ext i; fin_cases i <;> simp [*]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Exact degree and multiplicity values $(\nu_{(5, 5)/\mathbb{F}_2}(d),
\eta_{(5, 5)/\mathbb{F}_2}(d))$ across the four divisor tuples
$d \in \mathrm{Div}_{(5, 5)} = \{(1, 1), (1, 5), (5, 1), (5, 5)\}$:
$(4, 4)$, $(4, 1)$, $(4, 1)$, and $(1, 1)$. -/
theorem workedExample_nu_eta_values :
    (orbitLength ![5, 5] ![1, 1] (Fintype.card (ZMod 2)) = 4 ∧
      orbitCount ![5, 5] ![1, 1] (Fintype.card (ZMod 2)) = 4) ∧
    (orbitLength ![5, 5] ![1, 5] (Fintype.card (ZMod 2)) = 4 ∧
      orbitCount ![5, 5] ![1, 5] (Fintype.card (ZMod 2)) = 1) ∧
    (orbitLength ![5, 5] ![5, 1] (Fintype.card (ZMod 2)) = 4 ∧
      orbitCount ![5, 5] ![5, 1] (Fintype.card (ZMod 2)) = 1) ∧
    (orbitLength ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 1 ∧
      orbitCount ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 1) := by
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hphi5 : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
  have hnu11 : orbitLength ![5, 5] ![1, 1] 2 = 4 := by
    rw [orbitLength_five_five_two_ex, Nat.div_one, orderOf_two_mod_five_ex, Nat.lcm_self]
  have hnu15 : orbitLength ![5, 5] ![1, 5] 2 = 4 := by
    rw [orbitLength_five_five_two_ex, Nat.div_one, Nat.div_self (by decide : 0 < 5),
      orderOf_two_mod_five_ex, orderOf_two_mod_one_ex]; decide
  have hnu51 : orbitLength ![5, 5] ![5, 1] 2 = 4 := by
    rw [orbitLength_five_five_two_ex, Nat.div_self (by decide : 0 < 5), Nat.div_one,
      orderOf_two_mod_one_ex, orderOf_two_mod_five_ex]; decide
  have hnu55 : orbitLength ![5, 5] ![5, 5] 2 = 1 := by
    rw [orbitLength_five_five_two_ex, Nat.div_self (by decide : 0 < 5),
      orderOf_two_mod_one_ex, Nat.lcm_self]
  rw [hcard2]
  refine ⟨⟨hnu11, ?_⟩, ⟨hnu15, ?_⟩, ⟨hnu51, ?_⟩, ⟨hnu55, ?_⟩⟩
  · rw [orbitCount_def, hnu11, Fin.prod_univ_two]; simp [hphi5]
  · rw [orbitCount_def, hnu15, Fin.prod_univ_two]; simp [hphi5]
  · rw [orbitCount_def, hnu51, Fin.prod_univ_two]; simp [hphi5]
  · rw [orbitCount_def, hnu55, Fin.prod_univ_two]; simp

/-- The total number of simple components in the Wedderburn decomposition of
$\mathcal{C}_{(5, 5)/\mathbb{F}_2}$ equals $\sum_{d \in \mathrm{Div}_{(5, 5)}}
\eta_{(5, 5)/\mathbb{F}_2}(d) = 4 + 1 + 1 + 1 = 7$. -/
theorem workedExample_num_components :
    ∑ d ∈ divisorTuples ![5, 5], orbitCount ![5, 5] d (Fintype.card (ZMod 2)) = 7 := by
  have hmem1 : (![1, 1] : Fin 2 → ℕ) ∉ ({![1, 5], ![5, 1], ![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congr_fun h 1, fun h ↦ by simpa using congr_fun h 0,
      fun h ↦ by simpa using congr_fun h 0⟩
  have hmem2 : (![1, 5] : Fin 2 → ℕ) ∉ ({![5, 1], ![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by simpa using congr_fun h 0⟩
  have hmem3 : (![5, 1] : Fin 2 → ℕ) ∉ ({![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_singleton]; exact fun h ↦ by simpa using congr_fun h 1
  rw [divisorTuples_five_five_eq_ex, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
    Finset.sum_insert hmem3, Finset.sum_singleton,
    workedExample_nu_eta_values.1.2, workedExample_nu_eta_values.2.1.2,
    workedExample_nu_eta_values.2.2.1.2, workedExample_nu_eta_values.2.2.2.2]
  norm_num

private noncomputable def extensionAlgEquivOfEq (k : Type*) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a = b) :
    finiteFieldExtension k p a ha ≃ₐ[k] finiteFieldExtension k p b hb := by
  subst hab; exact AlgEquiv.refl

private noncomputable def extensionOneAlgEquiv (k : Type*) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    finiteFieldExtension k p 1 (by decide) ≃ₐ[k] k :=
  have : NeZero 1 := ⟨by decide⟩
  (FiniteField.algEquivExtension k p 1 k (Module.finrank_self k)).symm

private noncomputable def zmodAlgEquivOfAlgEquiv {A B : Type*} [Ring A] [Ring B]
    {instA₁ instA₂ : Algebra (ZMod 2) A} {instB₁ instB₂ : Algebra (ZMod 2) B}
    (φ : @AlgEquiv (ZMod 2) A B _ _ _ instA₁ instB₁) :
    @AlgEquiv (ZMod 2) A B _ _ _ instA₂ instB₂ :=
  let e := @AlgEquiv.toEquiv (ZMod 2) A B _ _ _ instA₁ instB₁ φ
  let hmul := @AlgEquiv.map_mul' (ZMod 2) A B _ _ _ instA₁ instB₁ φ
  let hadd := @AlgEquiv.map_add' (ZMod 2) A B _ _ _ instA₁ instB₁ φ
  let f : A →+* B :=
    { toFun := e
      map_one' := by
        have h := hmul 1 (e.symm 1)
        change e (1 * e.symm 1) = e 1 * e (e.symm 1) at h
        simpa using h.symm
      map_mul' := hmul
      map_zero' := by
        have h := hadd 0 (e.symm 0)
        change e (0 + e.symm 0) = e 0 + e (e.symm 0) at h
        simpa using h.symm
      map_add' := hadd }
  { toEquiv := e
    map_mul' := hmul
    map_add' := hadd
    commutes' := fun r ↦ DFunLike.congr_fun
      (Subsingleton.elim (f.comp (@algebraMap (ZMod 2) A _ _ instA₂))
        (@algebraMap (ZMod 2) B _ _ instB₂)) r }

/-- **Explicit Wedderburn Decomposition of $\mathcal{C}_{(5, 5)/\mathbb{F}_2}$**:
$\mathcal{C}_{(5, 5)/\mathbb{F}_2} \simeq_{\mathrm{Alg}[\mathbb{F}_2]}
\mathbb{F}_2 \times (\mathrm{Fin}\, 6 \to \mathbb{F}_{2^4})$. -/
noncomputable def workedExample_wedderburnEquiv :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    CirculantRing (ZMod 2) ![5, 5] ≃ₐ[ZMod 2]
      ZMod 2 × (Fin 6 → FiniteField.Extension (ZMod 2) 2 4) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : ∀ i : Fin 2, 0 < (![5, 5] : Fin 2 → ℕ) i := by decide
  have hss : IsSemisimpleRing (CirculantRing (ZMod 2) ![5, 5]) :=
    (isSemisimpleRing_iff_forall_coprime_fintypeCard hm).mpr (by intro i; fin_cases i <;> decide)
  let e : CirculantRing (ZMod 2) ![5, 5] ≃ₐ[ZMod 2]
      ∀ d : divisorTuples ![5, 5],
        Fin (orbitCount ![5, 5] d.1 (Fintype.card (ZMod 2))) →
          finiteFieldExtension (ZMod 2) 2 (orbitLength ![5, 5] d.1 (Fintype.card (ZMod 2)))
            (orbitLength_pos d.2 (by intro i; fin_cases i <;> decide)) :=
    zmodAlgEquivOfAlgEquiv (finiteFieldWedderburnEquiv (k := ZMod 2) 2 hm)
  let d11 : divisorTuples ![5, 5] := ⟨![1, 1], by rw [divisorTuples_five_five_eq_ex]; simp⟩
  let d15 : divisorTuples ![5, 5] := ⟨![1, 5], by rw [divisorTuples_five_five_eq_ex]; simp⟩
  let d51 : divisorTuples ![5, 5] := ⟨![5, 1], by rw [divisorTuples_five_five_eq_ex]; simp⟩
  let d55 : divisorTuples ![5, 5] := ⟨![5, 5], by rw [divisorTuples_five_five_eq_ex]; simp⟩
  have h11_nu : orbitLength ![5, 5] d11.1 (Fintype.card (ZMod 2)) = 4 :=
    workedExample_nu_eta_values.1.1
  have h15_nu : orbitLength ![5, 5] d15.1 (Fintype.card (ZMod 2)) = 4 :=
    workedExample_nu_eta_values.2.1.1
  have h51_nu : orbitLength ![5, 5] d51.1 (Fintype.card (ZMod 2)) = 4 :=
    workedExample_nu_eta_values.2.2.1.1
  have h55_nu : orbitLength ![5, 5] d55.1 (Fintype.card (ZMod 2)) = 1 :=
    workedExample_nu_eta_values.2.2.2.1
  have h11_eta : orbitCount ![5, 5] d11.1 (Fintype.card (ZMod 2)) = 4 :=
    workedExample_nu_eta_values.1.2
  have h15_eta : orbitCount ![5, 5] d15.1 (Fintype.card (ZMod 2)) = 1 :=
    workedExample_nu_eta_values.2.1.2
  have h51_eta : orbitCount ![5, 5] d51.1 (Fintype.card (ZMod 2)) = 1 :=
    workedExample_nu_eta_values.2.2.1.2
  have h55_eta : orbitCount ![5, 5] d55.1 (Fintype.card (ZMod 2)) = 1 :=
    workedExample_nu_eta_values.2.2.2.2
  have huniv_d : (Finset.univ : Finset (divisorTuples ![5, 5])) = {d11, d15, d51, d55} := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, d11, d15, d51, d55]
    have hd : d.1 ∈ ({![1, 1], ![1, 5], ![5, 1], ![5, 5]} : Finset (Fin 2 → ℕ)) :=
      divisorTuples_five_five_eq_ex ▸ d.2
    simpa using hd
  have hne_11_15 : d11 ≠ d15 := fun h ↦ by
    simpa [d11, d15] using congr_fun (congrArg Subtype.val h) 1
  have hne_11_51 : d11 ≠ d51 := fun h ↦ by
    simpa [d11, d51] using congr_fun (congrArg Subtype.val h) 0
  have hne_11_55 : d11 ≠ d55 := fun h ↦ by
    simpa [d11, d55] using congr_fun (congrArg Subtype.val h) 0
  have hne_15_51 : d15 ≠ d51 := fun h ↦ by
    simpa [d15, d51] using congr_fun (congrArg Subtype.val h) 0
  have hne_15_55 : d15 ≠ d55 := fun h ↦ by
    simpa [d15, d55] using congr_fun (congrArg Subtype.val h) 0
  have hne_51_55 : d51 ≠ d55 := fun h ↦ by
    simpa [d51, d55] using congr_fun (congrArg Subtype.val h) 1
  let iso55 :=
    (zmodAlgEquivOfAlgEquiv
      (extensionAlgEquivOfEq (ZMod 2) 2 (by omega) (by decide : 0 < 1) h55_nu)).trans
    (zmodAlgEquivOfAlgEquiv (extensionOneAlgEquiv (ZMod 2) 2))
  let e_f2 : (Fin (orbitCount ![5, 5] d55.1 (Fintype.card (ZMod 2))) →
      finiteFieldExtension (ZMod 2) 2 (orbitLength ![5, 5] d55.1 (Fintype.card (ZMod 2)))
        (by omega)) ≃ₐ[ZMod 2] ZMod 2 :=
    { toFun := fun f ↦ iso55 (f ⟨0, by omega⟩)
      invFun := fun z _ ↦ iso55.symm z
      left_inv := fun f ↦ funext fun j ↦ by
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj; simp
      right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ by simp
      commutes' := fun _ ↦ by simp }
  let cast4 (d : divisorTuples ![5, 5])
      (hnu : orbitLength ![5, 5] d.1 (Fintype.card (ZMod 2)) = 4) :
      finiteFieldExtension (ZMod 2) 2 (orbitLength ![5, 5] d.1 (Fintype.card (ZMod 2)))
        (by omega) ≃ₐ[ZMod 2] FiniteField.Extension (ZMod 2) 2 4 :=
    zmodAlgEquivOfAlgEquiv (extensionAlgEquivOfEq (ZMod 2) 2 (by omega) (by decide : 0 < 4) hnu)
  let idx6 : Fin 6 ≃ (Fin 4 ⊕ Fin 1) ⊕ Fin 1 :=
    (finCongr (by decide : 6 = (4 + 1) + 1)).trans
      ((finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  let e_rest :
      ((d : divisorTuples ![5, 5]) →
        Fin (orbitCount ![5, 5] d.1 (Fintype.card (ZMod 2))) →
          finiteFieldExtension (ZMod 2) 2 (orbitLength ![5, 5] d.1 (Fintype.card (ZMod 2)))
            (orbitLength_pos d.2 (by intro i; fin_cases i <;> decide))) ≃ₐ[ZMod 2]
      ZMod 2 × (Fin 6 → FiniteField.Extension (ZMod 2) 2 4) :=
    { toFun := fun f ↦
        (e_f2 (f d55), fun j ↦ match idx6 j with
          | Sum.inl (Sum.inl i4) => cast4 d11 h11_nu (f d11 ⟨i4.1, by omega⟩)
          | Sum.inl (Sum.inr i1) => cast4 d15 h15_nu (f d15 ⟨i1.1, by omega⟩)
          | Sum.inr i1 => cast4 d51 h51_nu (f d51 ⟨i1.1, by omega⟩))
      invFun := fun p d j ↦
        if hd11 : d = d11 then
          hd11 ▸ (cast4 d11 h11_nu).symm
            (p.2 (idx6.symm (Sum.inl (Sum.inl (Fin.cast (hd11 ▸ h11_eta) j)))))
        else if hd15 : d = d15 then
          hd15 ▸ (cast4 d15 h15_nu).symm
            (p.2 (idx6.symm (Sum.inl (Sum.inr (Fin.cast (hd15 ▸ h15_eta) j)))))
        else if hd51 : d = d51 then
          hd51 ▸ (cast4 d51 h51_nu).symm
            (p.2 (idx6.symm (Sum.inr (Fin.cast (hd51 ▸ h51_eta) j))))
        else
          have hd55 : d = d55 := by
            have hmem : d ∈ (Finset.univ : Finset (divisorTuples ![5, 5])) := Finset.mem_univ d
            rw [huniv_d] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd rfl hd11
            · exact absurd rfl hd15
            · exact absurd rfl hd51
            · rfl
          hd55 ▸ e_f2.symm p.1 (hd55 ▸ j)
      left_inv := fun f ↦ by
        ext d j
        have hmem : d ∈ (Finset.univ : Finset (divisorTuples ![5, 5])) := Finset.mem_univ d
        rw [huniv_d] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · simp [idx6.apply_symm_apply]
        · simp only [hne_11_15.symm, ↓reduceDIte, idx6.apply_symm_apply, AlgEquiv.symm_apply_apply]
          congr 1
        · simp only [hne_11_51.symm, hne_15_51.symm, ↓reduceDIte, idx6.apply_symm_apply,
            AlgEquiv.symm_apply_apply]
          congr 1
        · simp only [hne_11_55.symm, hne_15_55.symm, hne_51_55.symm, ↓reduceDIte]
          exact congr_fun (e_f2.left_inv (f d55)) j
      right_inv := fun p ↦ by
        ext
        · simp only [hne_11_55.symm, hne_15_55.symm, hne_51_55.symm, ↓reduceDIte]
          exact e_f2.apply_symm_apply p.1
        · rename_i j
          rcases h : idx6 j with (i4 | i1) | i1
          · have hj : idx6.symm (Sum.inl (Sum.inl i4)) = j := by rw [← h, idx6.symm_apply_apply]
            simp [h, hj]
          · obtain rfl : i1 = 0 := Subsingleton.elim _ _
            have hj : idx6.symm (Sum.inl (Sum.inr 0)) = j := by rw [← h, idx6.symm_apply_apply]
            simp [h, hne_11_15.symm, hj]
          · obtain rfl : i1 = 0 := Subsingleton.elim _ _
            have hj : idx6.symm (Sum.inr 0) = j := by rw [← h, idx6.symm_apply_apply]
            simp [h, hne_11_51.symm, hne_15_51.symm, hj]
      map_mul' := fun _ _ ↦ by
        ext; · simp
        · rename_i j; rcases h : idx6 j with (i4 | i1) | i1 <;> simp [h]
      map_add' := fun _ _ ↦ by
        ext; · simp
        · rename_i j; rcases h : idx6 j with (i4 | i1) | i1 <;> simp [h]
      commutes' := fun _ ↦ by
        ext; · simp
        · rename_i j; rcases h : idx6 j with (i4 | i1) | i1 <;> simp [h] }
  exact e.trans e_rest

end CirculantRing

end Papers.arxiv_2406_11436
