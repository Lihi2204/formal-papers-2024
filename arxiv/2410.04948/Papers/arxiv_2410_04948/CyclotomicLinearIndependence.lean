module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Cyclotomic Irreducibility and Linear Independence over $\mathbb{Q}(\omega_m)$

This module formalizes the Galois-theoretic cyclotomic linear-independence fact invoked in the
proof of Lemma 3.4 (`\label{qn0}`, `main.tex:290–291`, citing `[kang]`) of Kiss, Londner,
Matolcsi, and Somlai, *A lonely weak tile* (`arXiv:2410.04948`):

1. **Primitive Roots and the Cyclotomic Subfield $\mathbb{Q}(\omega_m) \subseteq \mathbb{C}$**:
   - `isPrimitiveRoot_stdAddChar_one`: $\omega_n = \mathrm{ZMod.stdAddChar}\ (1 : \mathrm{ZMod}\ n)$
     is a primitive $n$-th root of unity in $\mathbb{C}$.
   - `cyclotomicSubfield`: $\mathbb{Q}(\omega_m) = \mathrm{IntermediateField.adjoin}\ \mathbb{Q}\
     \{\omega_m\} \subseteq \mathbb{C}$, together with membership of all $d$-th roots of unity for
     $d \mid m$, and in particular $\omega_6^a, \omega_p^b, \omega_6^a \omega_p^b \in
     \mathbb{Q}(\omega_{6p})$.
   - `isCyclotomicExtension_cyclotomicSubfield` and `finrank_cyclotomicSubfield`:
     $[\mathbb{Q}(\omega_m) : \mathbb{Q}] = \varphi(m)$.
2. **Irreducibility of $\Phi_q$ over $\mathbb{Q}(\omega_m)$ for Coprime $m$ and $q$**:
   - `irreducible_cyclotomic_over_cyclotomicSubfield_of_coprime` and
     `irreducible_cyclotomic_over_cyclotomicSubfield`: for $\gcd(m, q) = 1$, $\Phi_q$ is
     irreducible over $\mathbb{Q}(\omega_m)$.
   - `minpoly_stdAddChar_one_over_cyclotomicSubfield` and
     `minpoly_stdAddChar_one_over_cyclotomicSubfield_eq_sum`: the minimal polynomial of $\omega_q$
     over $\mathbb{Q}(\omega_m)$ is $\Phi_q(X) = \sum_{j=0}^{q-1} X^j$.
3. **Equal-Coefficients Theorem and Linear Independence (`main.tex:290`)**:
   - `eq_of_sum_pow_stdAddChar_one_eq_zero_of_mem_cyclotomicSubfield` and
     `eq_of_sum_stdAddChar_eq_zero_of_mem_cyclotomicSubfield`: if $\beta_j \in \mathbb{Q}(\omega_m)$
     and $\sum_{j=0}^{q-1} \beta_j \omega_q^j = 0$, then all $\beta_j$ are equal.
   - `eq_of_sum_stdAddChar_mul_eq_zero_of_mem_cyclotomicSubfield` and
     `eq_zero_of_sum_stdAddChar_mul_eq_zero_of_exists_zero`: reindexed form for nonzero
     frequencies $\gamma_2 \in \mathbb{Z}/q\mathbb{Z} \setminus \{0\}$ and vanishing when one
     coefficient is $0$.
   - `linearIndependent_pow_stdAddChar_one_over_cyclotomicSubfield`: linear independence of
     $\{1, \omega_q, \dots, \omega_q^{q-2}\}$ over $\mathbb{Q}(\omega_m)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_04948

/-! ### 1. Primitive Roots of Unity and the Cyclotomic Subfield $\mathbb{Q}(\omega_m)$ -/

/-- Explicit exponential formula for the standard primitive $n$-th root of unity
$\omega_n = \mathrm{ZMod.stdAddChar}\ (1 : \mathrm{ZMod}\ n) = e^{2\pi i / n}$. -/
theorem stdAddChar_one_eq_exp (n : ℕ) [NeZero n] :
    ZMod.stdAddChar (1 : ZMod n) = Complex.exp (2 * Real.pi * Complex.I / n) := by
  have h := ZMod.stdAddChar_coe (N := n) (1 : ℤ)
  simpa using h

/-- For every $n \ne 0$, $\omega_n = \mathrm{ZMod.stdAddChar}\ (1 : \mathrm{ZMod}\ n)$ is a
primitive $n$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_stdAddChar_one (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
  rw [stdAddChar_one_eq_exp]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- For every $k \in \mathbb{N}$,
$\mathrm{ZMod.stdAddChar}\ (k : \mathrm{ZMod}\ n) = \omega_n^k$. -/
theorem stdAddChar_natCast_eq_pow (n : ℕ) [NeZero n] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) = (ZMod.stdAddChar (1 : ZMod n)) ^ k := by
  have hcast : (k : ZMod n) = k • (1 : ZMod n) := by simp
  rw [hcast, AddChar.map_nsmul_eq_pow]

/-- Every value $\mathrm{ZMod.stdAddChar}\ x$ for $x \in \mathbb{Z}/n\mathbb{Z}$ equals
$\omega_n^{x.\mathrm{val}}$. -/
theorem stdAddChar_eq_pow_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x = (ZMod.stdAddChar (1 : ZMod n)) ^ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact stdAddChar_natCast_eq_pow n x.val

/-- Every value of $\mathrm{ZMod.stdAddChar}$ on $\mathbb{Z}/n\mathbb{Z}$ is an $n$-th root of
unity. -/
theorem stdAddChar_pow_eq_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (ZMod.stdAddChar x) ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- The cyclotomic subfield $\mathbb{Q}(\omega_m) \subseteq \mathbb{C}$ generated over $\mathbb{Q}$
by $\omega_m = \mathrm{ZMod.stdAddChar}\ (1 : \mathrm{ZMod}\ m)$. -/
noncomputable def cyclotomicSubfield (m : ℕ) [NeZero m] : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod m)}

theorem cyclotomicSubfield_def (m : ℕ) [NeZero m] :
    cyclotomicSubfield m = IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod m)} := by
  rfl

/-- The generator $\omega_m$ belongs to $\mathbb{Q}(\omega_m)$. -/
theorem stdAddChar_one_mem_cyclotomicSubfield (m : ℕ) [NeZero m] :
    ZMod.stdAddChar (1 : ZMod m) ∈ cyclotomicSubfield m :=
  IntermediateField.subset_adjoin ℚ {ZMod.stdAddChar (1 : ZMod m)} rfl

/-- Every $m$-th root of unity in $\mathbb{C}$ belongs to $\mathbb{Q}(\omega_m)$. -/
theorem mem_cyclotomicSubfield_of_pow_eq_one {m : ℕ} [NeZero m] {z : ℂ} (hz : z ^ m = 1) :
    z ∈ cyclotomicSubfield m := by
  rw [cyclotomicSubfield_def,
    (isPrimitiveRoot_stdAddChar_one m).adjoin_singleton_eq_adjoin_nth_roots]
  exact IntermediateField.subset_adjoin ℚ _ hz

/-- Every value $\mathrm{ZMod.stdAddChar}\ x$ ($x \in \mathbb{Z}/m\mathbb{Z}$) lies in
$\mathbb{Q}(\omega_m)$. -/
theorem stdAddChar_mem_cyclotomicSubfield {m : ℕ} [NeZero m] (x : ZMod m) :
    ZMod.stdAddChar x ∈ cyclotomicSubfield m :=
  mem_cyclotomicSubfield_of_pow_eq_one (stdAddChar_pow_eq_one x)

/-- If $d \mid m$, then every value $\mathrm{ZMod.stdAddChar}\ x$ for $x \in \mathbb{Z}/d\mathbb{Z}$
lies in $\mathbb{Q}(\omega_m)$. -/
theorem stdAddChar_mem_cyclotomicSubfield_of_dvd {d m : ℕ} [NeZero d] [NeZero m]
    (hd : d ∣ m) (x : ZMod d) :
    ZMod.stdAddChar x ∈ cyclotomicSubfield m := by
  rcases hd with ⟨k, rfl⟩
  refine mem_cyclotomicSubfield_of_pow_eq_one ?_
  rw [pow_mul, stdAddChar_pow_eq_one, one_pow]

/-- Every $6$-th root of unity $\omega_6^a$ lies in $\mathbb{Q}(\omega_{6p})$. -/
theorem stdAddChar_zmodSix_mem_cyclotomicSubfield_six_mul (p : ℕ) [NeZero p] (a : ZMod 6) :
    ZMod.stdAddChar a ∈ cyclotomicSubfield (6 * p) :=
  stdAddChar_mem_cyclotomicSubfield_of_dvd (dvd_mul_right 6 p) a

/-- Every $p$-th root of unity $\omega_p^b$ lies in $\mathbb{Q}(\omega_{6p})$. -/
theorem stdAddChar_zmod_mem_cyclotomicSubfield_six_mul (p : ℕ) [NeZero p] (b : ZMod p) :
    ZMod.stdAddChar b ∈ cyclotomicSubfield (6 * p) :=
  stdAddChar_mem_cyclotomicSubfield_of_dvd (dvd_mul_left p 6) b

/-- Every product $\omega_6^a \omega_p^b$ lies in $\mathbb{Q}(\omega_{6p})$. -/
theorem stdAddChar_mul_stdAddChar_mem_cyclotomicSubfield_six_mul (p : ℕ) [NeZero p]
    (a : ZMod 6) (b : ZMod p) :
    ZMod.stdAddChar a * ZMod.stdAddChar b ∈ cyclotomicSubfield (6 * p) :=
  mul_mem (stdAddChar_zmodSix_mem_cyclotomicSubfield_six_mul p a)
    (stdAddChar_zmod_mem_cyclotomicSubfield_six_mul p b)

/-- $\mathbb{Q}(\omega_m)/\mathbb{Q}$ is an $m$-th cyclotomic extension. -/
theorem isCyclotomicExtension_cyclotomicSubfield (m : ℕ) [NeZero m] :
    IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
  (isPrimitiveRoot_stdAddChar_one m).isCyclotomicExtension_adjoin_singleton

/-- The degree of $\mathbb{Q}(\omega_m)$ over $\mathbb{Q}$ is Euler's totient $\varphi(m)$. -/
theorem finrank_cyclotomicSubfield (m : ℕ) [NeZero m] :
    Module.finrank ℚ (cyclotomicSubfield m) = m.totient := by
  have : IsCyclotomicExtension {m} ℚ (cyclotomicSubfield m) :=
    isCyclotomicExtension_cyclotomicSubfield m
  exact IsCyclotomicExtension.finrank (cyclotomicSubfield m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

/-! ### 2. Irreducibility of $\Phi_q$ over $\mathbb{Q}(\omega_m)$ for Coprime $m$ and $q$ -/

/-- For coprime positive integers $m$ and $n$, the $n$-th cyclotomic polynomial $\Phi_n$ is
irreducible over $\mathbb{Q}(\omega_m)$. -/
theorem irreducible_cyclotomic_over_cyclotomicSubfield_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) :
    Irreducible (Polynomial.cyclotomic n (cyclotomicSubfield m)) := by
  let K : IntermediateField ℚ ℂ := cyclotomicSubfield m
  let ωm : ℂ := ZMod.stdAddChar (1 : ZMod m)
  let ωn : ℂ := ZMod.stdAddChar (1 : ZMod n)
  let L : IntermediateField K ℂ := IntermediateField.adjoin K {ωn}
  let Lℚ : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have : IsCyclotomicExtension {m} ℚ K := isCyclotomicExtension_cyclotomicSubfield m
  have : IsCyclotomicExtension {n} K L :=
    (isPrimitiveRoot_stdAddChar_one n).isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {n} K L
  have hfinLℚ : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : FiniteDimensional ℚ Lℚ := hfinLℚ
  have hωm_mem : ωm ∈ Lℚ := by
    change ωm ∈ L
    have hmK : ωm ∈ K := stdAddChar_one_mem_cyclotomicSubfield m
    exact IntermediateField.algebraMap_mem L ⟨ωm, hmK⟩
  have hωn_mem : ωn ∈ Lℚ := by
    change ωn ∈ L
    exact IntermediateField.subset_adjoin K {ωn} rfl
  have hprim_lcm := (isPrimitiveRoot_stdAddChar_one m).pow_mul_pow_lcm
    (isPrimitiveRoot_stdAddChar_one n) (NeZero.ne m) (NeZero.ne n)
  rw [hcop.lcm_eq_mul] at hprim_lcm
  set ζ : ℂ := ωm ^ (m / Nat.factorizationLCMLeft m n) * ωn ^ (n / Nat.factorizationLCMRight m n)
  have hζ_mem : ζ ∈ Lℚ := mul_mem (pow_mem hωm_mem _) (pow_mem hωn_mem _)
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hML : M ≤ Lℚ := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have : IsCyclotomicExtension {m * n} ℚ M :=
    hprim_lcm.isCyclotomicExtension_adjoin_singleton
  have hfinM : Module.finrank ℚ M = (m * n).totient :=
    IsCyclotomicExtension.finrank M (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (m * n)))
  have hfinK_eq : Module.finrank ℚ K = m.totient := finrank_cyclotomicSubfield m
  have hle : Module.finrank ℚ M ≤ Module.finrank ℚ Lℚ :=
    IntermediateField.finrank_le_of_le_right hML
  have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hbound : m.totient * n.totient ≤ m.totient * Module.finrank K L := by
    calc
      m.totient * n.totient = (m * n).totient := (Nat.totient_mul hcop).symm
      _ = Module.finrank ℚ M := hfinM.symm
      _ ≤ Module.finrank ℚ Lℚ := hle
      _ = Module.finrank ℚ L := rfl
      _ = Module.finrank ℚ K * Module.finrank K L := hmul.symm
      _ = m.totient * Module.finrank K L := by rw [hfinK_eq]
  have htot_le : n.totient ≤ Module.finrank K L :=
    Nat.le_of_mul_le_mul_left hbound (Nat.totient_pos.mpr (NeZero.pos m))
  exact IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank K L htot_le

/-- For $m \ne 0$ and prime $q$ with $\gcd(m, q) = 1$, the cyclotomic polynomial $\Phi_q$ is
irreducible over $\mathbb{Q}(\omega_m)$ (`main.tex:290–291`, citing `[kang]`). -/
theorem irreducible_cyclotomic_over_cyclotomicSubfield {m q : ℕ} [NeZero m] [Fact q.Prime]
    (hcop : m.Coprime q) :
    Irreducible (Polynomial.cyclotomic q (cyclotomicSubfield m)) :=
  irreducible_cyclotomic_over_cyclotomicSubfield_of_coprime hcop

/-- The minimal polynomial of $\omega_q$ over $\mathbb{Q}(\omega_m)$ is $\Phi_q$ whenever
$\gcd(m, q) = 1$ and $q$ is prime. -/
theorem minpoly_stdAddChar_one_over_cyclotomicSubfield {m q : ℕ} [NeZero m] [Fact q.Prime]
    (hcop : m.Coprime q) :
    minpoly (cyclotomicSubfield m) (ZMod.stdAddChar (1 : ZMod q)) =
      Polynomial.cyclotomic q (cyclotomicSubfield m) :=
  ((isPrimitiveRoot_stdAddChar_one q).minpoly_eq_cyclotomic_of_irreducible
    (irreducible_cyclotomic_over_cyclotomicSubfield hcop)).symm

/-- Explicit formula for the minimal polynomial of $\omega_q$ over $\mathbb{Q}(\omega_m)$:
$\mathrm{minpoly}_{\mathbb{Q}(\omega_m)}(\omega_q) = \sum_{j=0}^{q-1} X^j$ (`main.tex:290`). -/
theorem minpoly_stdAddChar_one_over_cyclotomicSubfield_eq_sum {m q : ℕ} [NeZero m] [Fact q.Prime]
    (hcop : m.Coprime q) :
    minpoly (cyclotomicSubfield m) (ZMod.stdAddChar (1 : ZMod q)) =
      ∑ i ∈ Finset.range q, Polynomial.X ^ i := by
  rw [minpoly_stdAddChar_one_over_cyclotomicSubfield hcop, Polynomial.cyclotomic_prime]

/-! ### 3. Equal-Coefficients Theorem and Linear Independence (`main.tex:290`) -/

/-- **Equal-Coefficients Theorem (power form, `main.tex:290`)**: If $q$ is prime with
$\gcd(m, q) = 1$, $\beta_j \in \mathbb{Q}(\omega_m)$ for $0 \le j < q$, and
$\sum_{j=0}^{q-1} \beta_j \omega_q^j = 0$, then all coefficients $\beta_j$ are equal. -/
theorem eq_of_sum_pow_stdAddChar_one_eq_zero_of_mem_cyclotomicSubfield {m q : ℕ} [NeZero m]
    [Fact q.Prime] (hcop : m.Coprime q) {β : Fin q → ℂ}
    (hmem : ∀ j : Fin q, β j ∈ cyclotomicSubfield m)
    (hsum : ∑ j : Fin q, β j * (ZMod.stdAddChar (1 : ZMod q)) ^ (j : ℕ) = 0) :
    ∀ i j : Fin q, β i = β j := by
  let K : IntermediateField ℚ ℂ := cyclotomicSubfield m
  let ω : ℂ := ZMod.stdAddChar (1 : ZMod q)
  have hq : q.Prime := Fact.out
  have hq_pos : 0 < q := hq.pos
  have hq_sub_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  let last : Fin q := ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩
  let βK : Fin q → K := fun j ↦ ⟨β j, hmem j⟩
  let Q : Polynomial K := ∑ j : Fin q, Polynomial.C (βK j - βK last) * Polynomial.X ^ (j : ℕ)
  have hQ_coeff : ∀ k : ℕ,
      Q.coeff k = if hk : k < q then βK ⟨k, hk⟩ - βK last else 0 := by
    intro k
    have hsum_coeff :
        Q.coeff k = ∑ j : Fin q, (Polynomial.C (βK j - βK last) * Polynomial.X ^ (j : ℕ)).coeff k :=
      map_sum (Polynomial.lcoeff K k) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < q
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have hval : k ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        simp [hval]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : k ≠ (j : ℕ) := fun h ↦ hk (h ▸ j.2)
      simp [hval]
  have hQ_aeval : Polynomial.aeval ω Q = 0 := by
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hrew : ∀ j : Fin q,
        (algebraMap K ℂ) (βK j - βK last) * ω ^ (j : ℕ) =
          β j * ω ^ (j : ℕ) - β last * ω ^ (j : ℕ) := by
      intro j
      change (β j - β last) * ω ^ (j : ℕ) = _
      ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hgeom : ∑ j : Fin q, ω ^ (j : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ω ^ k)]
      exact (isPrimitiveRoot_stdAddChar_one q).geom_sum_eq_zero hq.one_lt
    rw [hsum, hgeom, mul_zero, sub_zero]
  have hdvd : Polynomial.cyclotomic q K ∣ Q := by
    rw [← minpoly_stdAddChar_one_over_cyclotomicSubfield hcop]
    exact minpoly.dvd K ω hQ_aeval
  have hdeg_lt : Q.natDegree < (Polynomial.cyclotomic q K).natDegree := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
    by_contra hge
    have hge' : q - 1 ≤ Q.natDegree := Nat.le_of_not_lt hge
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hge'
      omega
    have hcoeff_zero : Q.coeff Q.natDegree = 0 := by
      rw [hQ_coeff Q.natDegree]
      split_ifs with hlt
      · have heq : Q.natDegree = q - 1 := by omega
        have hfin : (⟨Q.natDegree, hlt⟩ : Fin q) = last := Fin.ext heq
        rw [hfin, sub_self]
      · rfl
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hcoeff_zero
  have hQ_zero : Q = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg_lt
  have hall : ∀ j : Fin q, β j = β last := by
    intro j
    have hj := hQ_coeff j.1
    rw [hQ_zero, Polynomial.coeff_zero] at hj
    simp only [j.2, ↓reduceDIte] at hj
    have hsub : βK j = βK last := sub_eq_zero.mp hj.symm
    exact congrArg Subtype.val hsub
  intro i j
  rw [hall i, hall j]

/-- **Equal-Coefficients Theorem (`ZMod q` form, `main.tex:290`)**: If $q$ is prime with
$\gcd(m, q) = 1$, $\beta : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ takes values in
$\mathbb{Q}(\omega_m)$, and $\sum_{j \in \mathbb{Z}/q\mathbb{Z}} \beta(j)\,\omega_q^j = 0$,
then $\beta$ is constant. -/
theorem eq_of_sum_stdAddChar_eq_zero_of_mem_cyclotomicSubfield {m q : ℕ} [NeZero m] [Fact q.Prime]
    (hcop : m.Coprime q) {β : ZMod q → ℂ}
    (hmem : ∀ j : ZMod q, β j ∈ cyclotomicSubfield m)
    (hsum : ∑ j : ZMod q, β j * ZMod.stdAddChar j = 0) :
    ∀ i j : ZMod q, β i = β j := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun j ↦ (j.1 : ZMod q)
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.2)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  have hsum' : ∑ j : Fin q, β (e j) * (ZMod.stdAddChar (1 : ZMod q)) ^ (j : ℕ) = 0 := by
    rw [← hsum]
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    simp [e, stdAddChar_natCast_eq_pow]
  have hconst := eq_of_sum_pow_stdAddChar_one_eq_zero_of_mem_cyclotomicSubfield hcop
    (fun j ↦ hmem (e j)) hsum'
  intro i j
  have h := hconst (e.symm i) (e.symm j)
  simpa using h

/-- **Reindexed Equal-Coefficients Corollary (`main.tex:290, 312`)**: For any nonzero frequency
$\gamma_2 \in \mathbb{Z}/q\mathbb{Z} \setminus \{0\}$, if $\beta : \mathbb{Z}/q\mathbb{Z} \to
\mathbb{C}$ takes values in $\mathbb{Q}(\omega_m)$ and
$\sum_{u_2 \in \mathbb{Z}/q\mathbb{Z}} \beta(u_2)\,\omega_q^{\gamma_2 u_2} = 0$, then $\beta$ is
constant. -/
theorem eq_of_sum_stdAddChar_mul_eq_zero_of_mem_cyclotomicSubfield {m q : ℕ} [NeZero m]
    [Fact q.Prime] (hcop : m.Coprime q) {γ₂ : ZMod q} (hγ₂ : γ₂ ≠ 0) {β : ZMod q → ℂ}
    (hmem : ∀ u₂ : ZMod q, β u₂ ∈ cyclotomicSubfield m)
    (hsum : ∑ u₂ : ZMod q, β u₂ * ZMod.stdAddChar (γ₂ * u₂) = 0) :
    ∀ u₂ v₂ : ZMod q, β u₂ = β v₂ := by
  let e : ZMod q ≃ ZMod q := Equiv.mulLeft₀ γ₂ hγ₂
  let β' : ZMod q → ℂ := fun j ↦ β (e.symm j)
  have hsum' : ∑ j : ZMod q, β' j * ZMod.stdAddChar j = 0 := by
    rw [← hsum]
    symm
    refine Fintype.sum_equiv e _ _ fun u₂ ↦ ?_
    change β u₂ * ZMod.stdAddChar (γ₂ * u₂) = β (e.symm (e u₂)) * ZMod.stdAddChar (e u₂)
    rw [e.symm_apply_apply]
    rfl
  have hconst := eq_of_sum_stdAddChar_eq_zero_of_mem_cyclotomicSubfield hcop
    (fun j ↦ hmem (e.symm j)) hsum'
  intro u₂ v₂
  have h := hconst (e u₂) (e v₂)
  simpa [β'] using h

/-- **Vanishing Corollary (`main.tex:335`)**: Under the hypotheses of
`eq_of_sum_stdAddChar_mul_eq_zero_of_mem_cyclotomicSubfield`, if at least one coefficient
$\beta(u_0)$ vanishes, then every coefficient $\beta(u_2)$ vanishes. -/
theorem eq_zero_of_sum_stdAddChar_mul_eq_zero_of_exists_zero {m q : ℕ} [NeZero m] [Fact q.Prime]
    (hcop : m.Coprime q) {γ₂ : ZMod q} (hγ₂ : γ₂ ≠ 0) {β : ZMod q → ℂ}
    (hmem : ∀ u₂ : ZMod q, β u₂ ∈ cyclotomicSubfield m)
    (hsum : ∑ u₂ : ZMod q, β u₂ * ZMod.stdAddChar (γ₂ * u₂) = 0)
    (hzero : ∃ u₀ : ZMod q, β u₀ = 0) :
    ∀ u₂ : ZMod q, β u₂ = 0 := by
  rcases hzero with ⟨u₀, hu₀⟩
  intro u₂
  rw [eq_of_sum_stdAddChar_mul_eq_zero_of_mem_cyclotomicSubfield hcop hγ₂ hmem hsum u₂ u₀, hu₀]

/-- The powers $1, \omega_q, \dots, \omega_q^{q-2}$ are linearly independent over
$\mathbb{Q}(\omega_m)$ whenever $q$ is prime and $\gcd(m, q) = 1$. -/
theorem linearIndependent_pow_stdAddChar_one_over_cyclotomicSubfield {m q : ℕ} [NeZero m]
    [Fact q.Prime] (hcop : m.Coprime q) :
    LinearIndependent (cyclotomicSubfield m)
      (fun j : Fin (q - 1) ↦ (ZMod.stdAddChar (1 : ZMod q)) ^ (j : ℕ)) := by
  have hq : q.Prime := Fact.out
  have hq_pos : 0 < q := hq.pos
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let β : Fin q → ℂ := fun k ↦ if hk : k.1 < q - 1 then (c ⟨k.1, hk⟩ : ℂ) else 0
  have hmem : ∀ k : Fin q, β k ∈ cyclotomicSubfield m := by
    intro k
    dsimp [β]
    split_ifs with hk
    · exact (c ⟨k.1, hk⟩).2
    · exact zero_mem (cyclotomicSubfield m)
  have hsum : ∑ k : Fin q, β k * (ZMod.stdAddChar (1 : ZMod q)) ^ (k : ℕ) = 0 := by
    have hsplit :
        ∑ k : Fin q, β k * (ZMod.stdAddChar (1 : ZMod q)) ^ (k : ℕ) =
          ∑ i : Fin (q - 1), (c i : ℂ) * (ZMod.stdAddChar (1 : ZMod q)) ^ (i : ℕ) := by
      have hrange : Finset.range q = Finset.range ((q - 1) + 1) := by
        rw [Nat.sub_add_cancel hq_pos]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          (if hk : k < q - 1 then (c ⟨k, hk⟩ : ℂ) else 0) *
            (ZMod.stdAddChar (1 : ZMod q)) ^ k),
        hrange, Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [i.2, ↓reduceDIte]
    rw [hsplit]
    simpa [Algebra.smul_def] using hc
  have hlast : β ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩ = 0 := by
    simp [β]
  have hj_lt : j.1 < q := lt_of_lt_of_le j.2 (Nat.sub_le q 1)
  have heq := eq_of_sum_pow_stdAddChar_one_eq_zero_of_mem_cyclotomicSubfield hcop hmem hsum
    ⟨j.1, hj_lt⟩ ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩
  rw [hlast] at heq
  have hj_val : (c j : ℂ) = 0 := by
    simpa [β, j.2] using heq
  exact Subtype.ext hj_val

end Papers.arxiv_2410_04948
