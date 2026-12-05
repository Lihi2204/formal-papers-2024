module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Bhattacharya, "The monomial
   expansion formula for Hall-Littlewood $P$-polynomials", arXiv:2407.14652,
   https://arxiv.org/abs/2407.14652. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.TableauCriterion
public import PaperLib.RepresentationTheory.HeckeAlgebra.AffineGL
public import Papers.arxiv_2407_14652.Tableaux

/-!
# The Symmetric Group, Parabolic Quotients, Columns, and Bruhat Order

This module formalizes Section 2 of `arXiv:2407.14652`: positive roots and root inversion sets for
the symmetric group `Equiv.Perm (Fin n)`, their reduced-word description and cardinality identity
with Coxeter length, stabilizer subgroups and minimal-length coset representatives for dominant
weights, positivity of pairings with inversion roots, Grassmannian coset representatives $u_I$
associated to columns, left multiplication of $u_E$ by simple transpositions, and the tableau
criterion for strong Bruhat order.

## Main declarations

* `Papers.arxiv_2407_14652.posRoots`, `invSet`, `mem_invSet_iff`, `invSet_eq_reduced_word`,
  `length_eq_card_invSet`: positive roots $R_+$, root inversion sets $\mathrm{Inv}(w)$, reduced
  word enumeration of $\mathrm{Inv}(w)$, and $\ell(w) = \#\mathrm{Inv}(w)$.
* `Papers.arxiv_2407_14652.stabSubgroup`, `minCosetReps`, `stabSubgroup_eq_parabolic`,
  `minCosetReps_eq_isMinimalCosetRep`, `sn_factorization`, `sn_factorization_length`,
  `weightDot_pos_of_mem_invSet`, `weightDot_fundWeight_reduced_eq_one`: stabilizer subgroups
  $S_{n, \mu}$, minimal coset representatives $S_n^\mu$, unique parabolic factorization, positive
  pairing $(\lambda, \beta) > 0$ for $\beta \in \mathrm{Inv}(u)$, and fundamental-weight pairing
  along reduced words.
* `Papers.arxiv_2407_14652.uCol`, `sn_parabolic_quotients`, `uColEquiv`, `sjE_comparison`,
  `length_transposition_mul_uCol`, `transposition_mul_uCol_of_ne`, `transposition_mul_uCol_of_eq`:
  Grassmannian coset representatives $u_I$, identification of $S_n^{\varpi_\ell}$, comparison of
  $s_j E$ with $E$ via root pairings, and action of $s_j$ on $u_E$.
* `Papers.arxiv_2407_14652.bruhat_tableau_condition`, `colLE_iff_uCol_bruhatLE`: tableau
  criterion for strong Bruhat order on $S_n$ and order embedding of columns via $I \mapsto u_I$.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* `\label{Snbraid1}`, `\label{siactZn}` (§2.1--§2.2): inherited via
  `TauCeti.permCoxeterSystem`, `HeckeAlgebra.permActWeight`, and
  `HeckeAlgebra.permActWeight_transposition_eq`.
* `\label{eq:Invset}`, `\label{len=inv}` (§2.3): `posRoots`, `invSet`, `mem_invSet_iff`,
  `invSet_eq_reduced_word`, `length_eq_card_invSet`.
* `\label{subsec:parabolicsubgrquotient}`,
  `\label{omegak1}` (§2.4): `stabSubgroup`, `minCosetReps`, `stabSubgroup_eq_parabolic`,
  `minCosetReps_eq_isMinimalCosetRep`, `sn_factorization`, `sn_factorization_length`,
  `weightDot_pos_of_mem_invSet`, `weightDot_fundWeight_reduced_eq_one`.
* `\label{Snparabolicquotients}`, `\label{lemma:sjuE}` (§2.5):
  `uCol`, `sn_parabolic_quotients`, `sjE_comparison`, `length_transposition_mul_uCol`,
  `transposition_mul_uCol_of_ne`, `transposition_mul_uCol_of_eq`.
* `\label{bruhattableaucondition}` (§2.6): `bruhat_tableau_condition`, `colLE_iff_uCol_bruhatLE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Positive roots, inversions, and reduced expressions -/

section PositiveRootsAndInversions

variable {n : ℕ}

private lemma sub_single_eq_sub_single_iff {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    (Pi.single i₁ 1 : Fin n → ℤ) - Pi.single j₁ 1 =
      (Pi.single i₂ 1 : Fin n → ℤ) - Pi.single j₂ 1 ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  have hi := congrFun h i₁
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₁, sub_zero] at hi
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hi
    by_cases hij : i₁ = j₂ <;> simp [hij] at hi
  subst hi_eq
  have hj := congrFun h j₁
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₁.symm, zero_sub] at hj
  refine ⟨rfl, ?_⟩
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at hj
  omega

/-- The set of positive roots $R_+ = \{\varepsilon_i - \varepsilon_j \mid i < j\}$ in
$\mathbb{Z}^n$. -/
def posRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    fun p ↦ Pi.single p.1 1 - Pi.single p.2 1

theorem posRoots_def (n : ℕ) :
    posRoots n = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ Pi.single p.1 1 - Pi.single p.2 1 := (rfl)

@[simp]
theorem mem_posRoots_iff {γ : Fin n → ℤ} :
    γ ∈ posRoots n ↔ ∃ i j : Fin n, i < j ∧ γ = Pi.single i 1 - Pi.single j 1 := by
  rw [posRoots_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Every simple root $\alpha_i = \varepsilon_i - \varepsilon_{i+1}$ is a positive root. -/
theorem simpleRoot_mem_posRoots (i : Fin (n - 1)) : HeckeAlgebra.simpleRoot i ∈ posRoots n :=
  mem_posRoots_iff.mpr ⟨strand i, strandSucc i, Fin.lt_def.mpr (by simp),
    HeckeAlgebra.simpleRoot_def i⟩

private lemma neg_notMem_posRoots {γ : Fin n → ℤ} (hγ : γ ∈ posRoots n) : -γ ∉ posRoots n := by
  obtain ⟨i, j, hij, rfl⟩ := mem_posRoots_iff.mp hγ
  rw [neg_sub, mem_posRoots_iff]
  rintro ⟨a, b, hab, heq⟩
  obtain ⟨rfl, rfl⟩ := (sub_single_eq_sub_single_iff hij.ne' hab.ne).mp heq
  exact lt_asymm hij hab

/-- The root inversion set $\mathrm{Inv}(w) = \{\gamma \in R_+ \mid w \gamma \in -R_+\}$ of a
permutation $w \in S_n$. -/
def invSet (w : Equiv.Perm (Fin n)) : Finset (Fin n → ℤ) :=
  (posRoots n).filter fun γ ↦ -HeckeAlgebra.permActWeight w γ ∈ posRoots n

theorem invSet_def (w : Equiv.Perm (Fin n)) :
    invSet w = (posRoots n).filter fun γ ↦ -HeckeAlgebra.permActWeight w γ ∈ posRoots n := (rfl)

/-- A vector belongs to `invSet w` if and only if it has the form $\varepsilon_i - \varepsilon_j$
with $i < j$ and $w(j) < w(i)$. -/
theorem mem_invSet_iff {w : Equiv.Perm (Fin n)} {γ : Fin n → ℤ} :
    γ ∈ invSet w ↔
      ∃ i j : Fin n, i < j ∧ w j < w i ∧ γ = Pi.single i 1 - Pi.single j 1 := by
  rw [invSet_def, Finset.mem_filter, mem_posRoots_iff]
  constructor
  · rintro ⟨⟨i, j, hij, rfl⟩, hneg⟩
    rw [HeckeAlgebra.permActWeight_sub, HeckeAlgebra.permActWeight_single,
      HeckeAlgebra.permActWeight_single, neg_sub, mem_posRoots_iff] at hneg
    obtain ⟨a, b, hab, heq⟩ := hneg
    obtain ⟨rfl, rfl⟩ := (sub_single_eq_sub_single_iff (w.injective.ne hij.ne') hab.ne).mp heq
    exact ⟨i, j, hij, hab, rfl⟩
  · rintro ⟨i, j, hij, hwji, rfl⟩
    refine ⟨⟨i, j, hij, rfl⟩, ?_⟩
    rw [HeckeAlgebra.permActWeight_sub, HeckeAlgebra.permActWeight_single,
      HeckeAlgebra.permActWeight_single, neg_sub, mem_posRoots_iff]
    exact ⟨w j, w i, hwji, rfl⟩

@[simp]
theorem invSet_one : invSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext γ
  simp only [mem_invSet_iff, Equiv.Perm.one_apply, Finset.notMem_empty, iff_false]
  rintro ⟨i, j, hij, hji, -⟩
  exact lt_asymm hij hji

private lemma invSet_transposition_mul_of_lt {v : Equiv.Perm (Fin n)} {a : Fin (n - 1)}
    (hv : v⁻¹ (strand a) < v⁻¹ (strandSucc a)) :
    invSet (transposition a * v) =
      insert (HeckeAlgebra.permActWeight v⁻¹ (HeckeAlgebra.simpleRoot a)) (invSet v) ∧
      HeckeAlgebra.permActWeight v⁻¹ (HeckeAlgebra.simpleRoot a) ∉ invSet v := by
  set β₀ := HeckeAlgebra.permActWeight v⁻¹ (HeckeAlgebra.simpleRoot a)
  have hβ₀_eq : β₀ = Pi.single (v⁻¹ (strand a)) 1 - Pi.single (v⁻¹ (strandSucc a)) 1 := by
    simp only [β₀, HeckeAlgebra.simpleRoot_def, HeckeAlgebra.permActWeight_sub,
      HeckeAlgebra.permActWeight_single]
  have hβ₀_pos : β₀ ∈ posRoots n := mem_posRoots_iff.mpr ⟨_, _, hv, hβ₀_eq⟩
  have hβ₀_notMem : β₀ ∉ invSet v := by
    rw [invSet_def, Finset.mem_filter, not_and]
    intro _
    have hact : HeckeAlgebra.permActWeight v β₀ = HeckeAlgebra.simpleRoot a := by
      simp only [β₀, ← HeckeAlgebra.permActWeight_mul, mul_inv_cancel,
        HeckeAlgebra.permActWeight_one]
    rw [hact]
    exact neg_notMem_posRoots (simpleRoot_mem_posRoots a)
  refine ⟨?_, hβ₀_notMem⟩
  ext γ
  rw [Finset.mem_insert]
  by_cases hγ : γ ∈ posRoots n
  · obtain ⟨x, y, hxy, rfl⟩ := mem_posRoots_iff.mp hγ
    have hpq_ne : v x ≠ v y := v.injective.ne hxy.ne
    have hnot_rev : ¬ ((v x).1 = a.1 + 1 ∧ (v y).1 = a.1) := by
      rintro ⟨hx, hy⟩
      have h1 : v x = strandSucc a := Fin.ext (by simp [hx])
      have h2 : v y = strand a := Fin.ext (by simp [hy])
      have hx' : x = v⁻¹ (strandSucc a) := by rw [← h1]; simp
      have hy' : y = v⁻¹ (strand a) := by rw [← h2]; simp
      exact lt_asymm hxy (hy' ▸ hx' ▸ hv)
    have hlhs : Pi.single x 1 - Pi.single y 1 ∈ invSet (transposition a * v) ↔
        transposition a (v y) < transposition a (v x) := by
      rw [mem_invSet_iff]
      constructor
      · rintro ⟨i, j, hij, hji, heq⟩
        obtain ⟨rfl, rfl⟩ := (sub_single_eq_sub_single_iff hxy.ne hij.ne).mp heq
        simpa only [Equiv.Perm.mul_apply] using hji
      · intro hlt
        exact ⟨x, y, hxy, by simpa only [Equiv.Perm.mul_apply] using hlt, rfl⟩
    have hrhs_mem : Pi.single x 1 - Pi.single y 1 ∈ invSet v ↔ v y < v x := by
      rw [mem_invSet_iff]
      constructor
      · rintro ⟨i, j, hij, hji, heq⟩
        obtain ⟨rfl, rfl⟩ := (sub_single_eq_sub_single_iff hxy.ne hij.ne).mp heq
        exact hji
      · exact fun hlt ↦ ⟨x, y, hxy, hlt, rfl⟩
    have hrhs_eq : Pi.single x 1 - Pi.single y 1 = β₀ ↔ (v x).1 = a.1 ∧ (v y).1 = a.1 + 1 := by
      rw [hβ₀_eq, sub_single_eq_sub_single_iff hxy.ne hv.ne]
      constructor
      · rintro ⟨rfl, rfl⟩
        simp
      · rintro ⟨hx, hy⟩
        have h1 : v x = strand a := Fin.ext (by simp [hx])
        have h2 : v y = strandSucc a := Fin.ext (by simp [hy])
        exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
    rw [hlhs, hrhs_eq, hrhs_mem, Fin.lt_def, Fin.lt_def, val_transposition_apply,
      val_transposition_apply]
    have hpq_val : (v x).1 ≠ (v y).1 := Fin.val_ne_of_ne hpq_ne
    split_ifs <;> omega
  · have hnot1 : γ ∉ invSet (transposition a * v) := fun h ↦
      hγ ((Finset.mem_filter.mp (invSet_def _ ▸ h)).1)
    have hnot2 : γ ∉ invSet v := fun h ↦ hγ ((Finset.mem_filter.mp (invSet_def _ ▸ h)).1)
    have hne : γ ≠ β₀ := fun h ↦ hγ (h ▸ hβ₀_pos)
    simp [hnot1, hnot2, hne]

private lemma lt_inv_wordProd_of_isReduced_cons {a : Fin (n - 1)} {ω' : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced (a :: ω')) :
    (permCoxeterSystem n).IsReduced ω' ∧
      ((permCoxeterSystem n).wordProd ω')⁻¹ (strand a) <
        ((permCoxeterSystem n).wordProd ω')⁻¹ (strandSucc a) := by
  have hred' : (permCoxeterSystem n).IsReduced ω' := by simpa using hred.drop 1
  set v := (permCoxeterSystem n).wordProd ω'
  have hnot_ld : ¬ (permCoxeterSystem n).IsLeftDescent v a := by
    intro hld
    have hlen1 := (permCoxeterSystem n).isLeftDescent_iff.mp hld
    have hlen2 : (permCoxeterSystem n).length ((permCoxeterSystem n).simple a * v) =
        ω'.length + 1 := by
      simpa only [(permCoxeterSystem n).wordProd_cons, List.length_cons] using hred.eq
    have hlen3 : (permCoxeterSystem n).length v = ω'.length := hred'.eq
    omega
  rw [isLeftDescent_permCoxeterSystem_iff] at hnot_ld
  exact ⟨hred', lt_of_le_of_ne (not_lt.mp hnot_ld) (v⁻¹.injective.ne (strand_ne_strandSucc a))⟩

/-- For a reduced word $\omega = (i_0, \dots, i_{\ell-1})$ representing $w \in S_n$, the root
inversion set of $w$ consists of the roots $(s_{i_{j+1}} \cdots s_{i_{\ell-1}})^{-1} \alpha_{i_j}$
for $0 \le j < \ell$. -/
theorem invSet_eq_reduced_word {w : Equiv.Perm (Fin n)} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω)
    (hw : (permCoxeterSystem n).wordProd ω = w) :
    invSet w = (Finset.univ : Finset (Fin ω.length)).image fun j ↦
      HeckeAlgebra.permActWeight
        ((permCoxeterSystem n).wordProd (ω.drop (j.1 + 1)))⁻¹
        (HeckeAlgebra.simpleRoot (ω.get j)) := by
  subst hw
  induction ω with
  | nil => simp
  | cons a ω' ih =>
    obtain ⟨hred', hv_lt⟩ := lt_inv_wordProd_of_isReduced_cons hred
    rw [(permCoxeterSystem n).wordProd_cons, permCoxeterSystem_simple,
      (invSet_transposition_mul_of_lt hv_lt).1, ih hred']
    ext γ
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by simp⟩
      · refine ⟨k.succ, ?_⟩
        simp only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem, List.getElem_cons_succ]
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact Or.inl (by simp)
      · exact Or.inr ⟨k, by simp only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem,
          List.getElem_cons_succ]⟩

/-- The Coxeter length of a permutation $w \in S_n$ equals the cardinality of its root inversion
set $\mathrm{Inv}(w)$. -/
theorem length_eq_card_invSet (w : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).length w = (invSet w).card := by
  obtain ⟨ω, hred, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [hred.eq]
  induction ω with
  | nil => simp
  | cons a ω' ih =>
    obtain ⟨hred', hv_lt⟩ := lt_inv_wordProd_of_isReduced_cons hred
    obtain ⟨hins, hnotMem⟩ := invSet_transposition_mul_of_lt hv_lt
    rw [(permCoxeterSystem n).wordProd_cons, permCoxeterSystem_simple, hins,
      Finset.card_insert_of_notMem hnotMem, List.length_cons, ih hred']

end PositiveRootsAndInversions

/-! ### Parabolic subgroups, minimal coset representatives, and root pairings -/

section ParabolicSubgroupsAndQuotients

variable {n : ℕ}

/-- The stabilizer subgroup $S_{n, \mu} = \{w \in S_n \mid w \mu = \mu\}$ of a weight
$\mu \in \mathbb{Z}^n$. -/
def stabSubgroup (μ : Fin n → ℤ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {w | HeckeAlgebra.permActWeight w μ = μ}
  one_mem' := HeckeAlgebra.permActWeight_one μ
  mul_mem' {u v} hu hv := by
    change HeckeAlgebra.permActWeight (u * v) μ = μ
    rw [HeckeAlgebra.permActWeight_mul, hv, hu]
  inv_mem' {u} hu := by
    change HeckeAlgebra.permActWeight u⁻¹ μ = μ
    have h := congrArg (HeckeAlgebra.permActWeight u⁻¹) hu
    rw [← HeckeAlgebra.permActWeight_mul, inv_mul_cancel, HeckeAlgebra.permActWeight_one] at h
    exact h.symm

@[simp]
theorem mem_stabSubgroup_iff {μ : Fin n → ℤ} {w : Equiv.Perm (Fin n)} :
    w ∈ stabSubgroup μ ↔ HeckeAlgebra.permActWeight w μ = μ :=
  Iff.rfl

/-- The set $S_n^\mu$ of minimal-length left coset representatives of $S_n / S_{n, \mu}$. -/
def minCosetReps (μ : Fin n → ℤ) : Set (Equiv.Perm (Fin n)) :=
  {u | ∀ v ∈ stabSubgroup μ,
    (permCoxeterSystem n).length u ≤ (permCoxeterSystem n).length (u * v)}

theorem minCosetReps_def (μ : Fin n → ℤ) :
    minCosetReps μ =
      {u | ∀ v ∈ stabSubgroup μ,
        (permCoxeterSystem n).length u ≤ (permCoxeterSystem n).length (u * v)} :=
  (rfl)

@[simp]
theorem mem_minCosetReps_iff {μ : Fin n → ℤ} {u : Equiv.Perm (Fin n)} :
    u ∈ minCosetReps μ ↔
      ∀ v ∈ stabSubgroup μ,
        (permCoxeterSystem n).length u ≤ (permCoxeterSystem n).length (u * v) :=
  Iff.rfl

/-- For a dominant weight $\lambda \in \mathbb{Z}^n$, the stabilizer $S_{n, \lambda}$ equals the
standard parabolic subgroup generated by $\{s_i \mid \lambda_i = \lambda_{i+1}\}$. -/
theorem stabSubgroup_eq_parabolic {lam : Fin n → ℤ} (hlam : Antitone lam) :
    stabSubgroup lam =
      (permCoxeterSystem n).parabolic {i | lam (strand i) = lam (strandSucc i)} := by
  ext w
  rw [mem_stabSubgroup_iff, HeckeAlgebra.permActWeight_eq_self_iff_mem_parabolic_of_antitone hlam]
  have hset : {i : Fin (n - 1) | HeckeAlgebra.weightDot lam (HeckeAlgebra.simpleRoot i) = 0} =
      {i : Fin (n - 1) | lam (strand i) = lam (strandSucc i)} := by
    ext i
    simp [sub_eq_zero]
  rw [hset]

/-- For a dominant weight $\lambda \in \mathbb{Z}^n$, the minimal coset representatives
$S_n^\lambda$ coincide with the Coxeter minimal coset representatives for the standard parabolic
subgroup generated by $\{s_i \mid \lambda_i = \lambda_{i+1}\}$. -/
theorem minCosetReps_eq_isMinimalCosetRep {lam : Fin n → ℤ} (hlam : Antitone lam) :
    minCosetReps lam =
      {u | (permCoxeterSystem n).IsMinimalCosetRep
        {i | lam (strand i) = lam (strandSucc i)} u} := by
  ext u
  rw [mem_minCosetReps_iff, Set.mem_ofPred_eq]
  constructor
  · intro hu
    rw [CoxeterSystem.isMinimalCosetRep_iff]
    intro i hi hdesc
    have hsi : (permCoxeterSystem n).simple i ∈ stabSubgroup lam := by
      rw [stabSubgroup_eq_parabolic hlam]
      exact (permCoxeterSystem n).simple_mem_parabolic hi
    have hle := hu _ hsi
    have hlt := (permCoxeterSystem n).isRightDescent_iff.mp hdesc
    omega
  · intro hu v hv
    rw [stabSubgroup_eq_parabolic hlam] at hv
    rw [(permCoxeterSystem n).length_mul_of_isMinimalCosetRep hu hv]
    omega

/-- Every permutation $w \in S_n$ factors uniquely as $w = u v$ with $u \in S_n^\mu$ and
$v \in S_{n, \mu}$ when $\mu \in \mathbb{Z}^n$ is dominant. -/
theorem existsUnique_minCosetReps_mul {μ : Fin n → ℤ} (hμ : Antitone μ)
    (w : Equiv.Perm (Fin n)) :
    ∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      p.1 ∈ minCosetReps μ ∧ p.2 ∈ stabSubgroup μ ∧ w = p.1 * p.2 := by
  simp_rw [minCosetReps_eq_isMinimalCosetRep hμ, stabSubgroup_eq_parabolic hμ, Set.mem_ofPred_eq]
  exact (permCoxeterSystem n).existsUnique_isMinimalCosetRep_mul _ w

/-- Coxeter lengths add across $S_n^\mu \times S_{n, \mu}$ for any dominant weight
$\mu \in \mathbb{Z}^n$. -/
theorem length_mul_of_mem_minCosetReps {μ : Fin n → ℤ} (hμ : Antitone μ)
    {u v : Equiv.Perm (Fin n)} (hu : u ∈ minCosetReps μ) (hv : v ∈ stabSubgroup μ) :
    (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v := by
  rw [minCosetReps_eq_isMinimalCosetRep hμ, Set.mem_ofPred_eq] at hu
  rw [stabSubgroup_eq_parabolic hμ] at hv
  exact (permCoxeterSystem n).length_mul_of_isMinimalCosetRep hu hv

/-- For a dominant weight $\mu \in \mathbb{Z}^n$, every $u \in S_n^\mu$ is Bruhat-less than or
equal to $u v$ for every $v \in S_{n, \mu}$. -/
theorem bruhatLE_mul_of_mem_minCosetReps {μ : Fin n → ℤ} (hμ : Antitone μ)
    {u v : Equiv.Perm (Fin n)} (hu : u ∈ minCosetReps μ) (hv : v ∈ stabSubgroup μ) :
    (permCoxeterSystem n).BruhatLE u (u * v) := by
  rw [minCosetReps_eq_isMinimalCosetRep hμ, Set.mem_ofPred_eq] at hu
  rw [stabSubgroup_eq_parabolic hμ] at hv
  exact hu.bruhatLE_mul (permCoxeterSystem n) hv

private lemma antitone_weightToInt {lam : Fin n → ℕ} (hlam : Antitone lam) :
    Antitone (weightToInt lam) :=
  (isDominant_iff _).mp ((isDominant_weightToInt_iff lam).mpr ((isDominantNat_iff lam).mpr hlam))

/-- Unique parabolic factorization for dominant nonnegative weights
$\lambda \in (\mathbb{Z}_{\ge 0}^n)_+$: every $w \in S_n$ decomposes uniquely as $w = u v$ with
$u \in S_n^\lambda$ and $v \in S_{n, \lambda}$. -/
theorem sn_factorization {lam : Fin n → ℕ} (hlam : Antitone lam) (w : Equiv.Perm (Fin n)) :
    ∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      p.1 ∈ minCosetReps (weightToInt lam) ∧
        p.2 ∈ stabSubgroup (weightToInt lam) ∧ w = p.1 * p.2 :=
  existsUnique_minCosetReps_mul (antitone_weightToInt hlam) w

/-- Length additivity for the parabolic factorization $w = u v$ associated to a dominant
nonnegative weight $\lambda \in (\mathbb{Z}_{\ge 0}^n)_+$. -/
theorem sn_factorization_length {lam : Fin n → ℕ} (hlam : Antitone lam)
    {w u v : Equiv.Perm (Fin n)} (hu : u ∈ minCosetReps (weightToInt lam))
    (hv : v ∈ stabSubgroup (weightToInt lam)) (hw : w = u * v) :
    (permCoxeterSystem n).length w =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v := by
  subst hw
  exact length_mul_of_mem_minCosetReps (antitone_weightToInt hlam) hu hv

/-- For a dominant weight $\mu \in \mathbb{Z}^n$, $u \in S_n^\mu$, and $\beta \in \mathrm{Inv}(u)$,
the pairing $(\mu, \beta)$ is strictly positive. -/
theorem weightDot_pos_of_mem_invSet_int {μ : Fin n → ℤ} (hμ : Antitone μ)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ minCosetReps μ) {β : Fin n → ℤ} (hβ : β ∈ invSet u) :
    0 < HeckeAlgebra.weightDot μ β := by
  obtain ⟨a, b, hab, -, hβ_eq⟩ := mem_invSet_iff.mp hβ
  have hnonneg : 0 ≤ HeckeAlgebra.weightDot μ β := by
    rw [hβ_eq, HeckeAlgebra.weightDot_comm, HeckeAlgebra.weightDot_sub_left,
      HeckeAlgebra.weightDot_comm _ μ, HeckeAlgebra.weightDot_comm _ μ,
      HeckeAlgebra.weightDot_single_right, HeckeAlgebra.weightDot_single_right]
    have hle : μ b ≤ μ a := hμ hab.le
    omega
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  obtain ⟨ω, hred, rfl⟩ := (permCoxeterSystem n).exists_isReduced u
  rw [invSet_eq_reduced_word hred rfl, Finset.mem_image] at hβ
  obtain ⟨j, -, rfl⟩ := hβ
  set ω₁ := ω.take j.1
  set i := ω.get j
  set ω₂ := ω.drop (j.1 + 1)
  set w₁ := (permCoxeterSystem n).wordProd ω₁
  set w₂ := (permCoxeterSystem n).wordProd ω₂
  have hω_split : ω = ω₁ ++ i :: ω₂ := by
    rw [← List.take_append_drop j.1 ω]
    congr 1
    simp [ω₂, i]
  have hpair : HeckeAlgebra.weightDot (HeckeAlgebra.permActWeight w₂ μ)
      (HeckeAlgebra.simpleRoot i) = 0 := by
    have hinv := HeckeAlgebra.weightDot_permActWeight w₂ μ
      (HeckeAlgebra.permActWeight w₂⁻¹ (HeckeAlgebra.simpleRoot i))
    rw [← HeckeAlgebra.permActWeight_mul, mul_inv_cancel, HeckeAlgebra.permActWeight_one] at hinv
    linarith [hzero]
  have hfix : HeckeAlgebra.permActWeight (transposition i) (HeckeAlgebra.permActWeight w₂ μ) =
      HeckeAlgebra.permActWeight w₂ μ := by
    rw [HeckeAlgebra.permActWeight_transposition_eq, hpair, zero_smul, sub_zero]
  have hv_mem : w₂⁻¹ * transposition i * w₂ ∈ stabSubgroup μ := by
    rw [mem_stabSubgroup_iff, HeckeAlgebra.permActWeight_mul, HeckeAlgebra.permActWeight_mul, hfix,
      ← HeckeAlgebra.permActWeight_mul, inv_mul_cancel, HeckeAlgebra.permActWeight_one]
  have hprod : (permCoxeterSystem n).wordProd ω * (w₂⁻¹ * transposition i * w₂) =
      (permCoxeterSystem n).wordProd (ω₁ ++ ω₂) := by
    conv_lhs => rw [hω_split]
    rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_cons,
      permCoxeterSystem_simple, (permCoxeterSystem n).wordProd_append]
    change (w₁ * (transposition i * w₂)) * (w₂⁻¹ * transposition i * w₂) = w₁ * w₂
    calc (w₁ * (transposition i * w₂)) * (w₂⁻¹ * transposition i * w₂)
        = w₁ * transposition i * (w₂ * w₂⁻¹) * transposition i * w₂ := by simp only [mul_assoc]
      _ = w₁ * (transposition i * transposition i) * w₂ := by simp only [mul_inv_cancel, mul_one,
          mul_assoc]
      _ = w₁ * w₂ := by rw [transposition_mul_self, mul_one]
  have hmin := mem_minCosetReps_iff.mp hu _ hv_mem
  rw [hprod, hred.eq] at hmin
  have hle_short := (permCoxeterSystem n).length_wordProd_le (ω₁ ++ ω₂)
  have hlen_split : ω.length = (ω₁ ++ ω₂).length + 1 := by
    conv_lhs => rw [hω_split]
    simp only [List.length_append, List.length_cons]
    omega
  omega

/-- For $\lambda \in (\mathbb{Z}_{\ge 0}^n)_+$, $u \in S_n^\lambda$, and
$\beta \in \mathrm{Inv}(u)$, the pairing $(\lambda, \beta)$ is strictly positive. -/
theorem weightDot_pos_of_mem_invSet {lam : Fin n → ℕ} (hlam : Antitone lam)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ minCosetReps (weightToInt lam))
    {β : Fin n → ℤ} (hβ : β ∈ invSet u) :
    0 < HeckeAlgebra.weightDot (weightToInt lam) β :=
  weightDot_pos_of_mem_invSet_int (antitone_weightToInt hlam) hu hβ

/-- Let $u \in S_n^{\varpi_k}$ with a reduced expression $u = s_{i_0} \cdots s_{i_{\ell-1}}$. Then
$(s_{i_{j+1}} \cdots s_{i_{\ell-1}} \varpi_k, \alpha_{i_j}) = 1$ for every $0 \le j < \ell$. -/
theorem weightDot_fundWeight_reduced_eq_one {k : ℕ} {u : Equiv.Perm (Fin n)}
    (hu : u ∈ minCosetReps (fundWeight n k)) {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω)
    (huω : (permCoxeterSystem n).wordProd ω = u) (j : Fin ω.length) :
    HeckeAlgebra.weightDot
      (HeckeAlgebra.permActWeight
        ((permCoxeterSystem n).wordProd (ω.drop (j.1 + 1))) (fundWeight n k))
      (HeckeAlgebra.simpleRoot (ω.get j)) = 1 := by
  set v := (permCoxeterSystem n).wordProd (ω.drop (j.1 + 1))
  set β := HeckeAlgebra.permActWeight v⁻¹ (HeckeAlgebra.simpleRoot (ω.get j))
  have hβ : β ∈ invSet u := by
    rw [invSet_eq_reduced_word hred huω, Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, rfl⟩
  have hpos : 0 < HeckeAlgebra.weightDot (fundWeight n k) β := by
    rw [← weightToInt_fundWeightNat] at hu ⊢
    exact weightDot_pos_of_mem_invSet (antitone_fundWeightNat n k) hu hβ
  obtain ⟨a, b, -, -, hβ_eq⟩ := mem_invSet_iff.mp hβ
  have hle : HeckeAlgebra.weightDot (fundWeight n k) β ≤ 1 := by
    rw [hβ_eq, HeckeAlgebra.weightDot_comm, HeckeAlgebra.weightDot_sub_left,
      HeckeAlgebra.weightDot_comm _ (fundWeight n k),
      HeckeAlgebra.weightDot_comm _ (fundWeight n k),
      HeckeAlgebra.weightDot_single_right, HeckeAlgebra.weightDot_single_right,
      fundWeight_apply, fundWeight_apply]
    split_ifs <;> omega
  have heq : HeckeAlgebra.weightDot (HeckeAlgebra.permActWeight v (fundWeight n k))
      (HeckeAlgebra.simpleRoot (ω.get j)) = HeckeAlgebra.weightDot (fundWeight n k) β := by
    have hinv := HeckeAlgebra.weightDot_permActWeight v (fundWeight n k) β
    simpa only [β, ← HeckeAlgebra.permActWeight_mul, mul_inv_cancel,
      HeckeAlgebra.permActWeight_one] using hinv
  rw [heq]
  omega

/-- The stabilizer subgroup $S_{n, \varpi_k}$ of the $k$-th fundamental weight coincides with the
maximal standard parabolic subgroup generated by `Equiv.Perm.grassmannianGenSet n k`. -/
theorem stabSubgroup_fundWeight_eq_parabolic (n k : ℕ) :
    stabSubgroup (fundWeight n k) =
      (permCoxeterSystem n).parabolic (Equiv.Perm.grassmannianGenSet n k) := by
  rw [stabSubgroup_eq_parabolic (antitone_fundWeight n k)]
  congr 1
  ext i
  rw [Set.mem_ofPred_eq, Equiv.Perm.mem_grassmannianGenSet_iff, fundWeight_apply, fundWeight_apply,
    val_strand, val_strandSucc]
  split_ifs <;> omega

/-- The minimal coset representatives $S_n^{\varpi_k}$ coincide with the Coxeter minimal coset
representatives for `Equiv.Perm.grassmannianGenSet n k`. -/
theorem minCosetReps_fundWeight_eq (n k : ℕ) :
    minCosetReps (fundWeight n k) =
      {u | (permCoxeterSystem n).IsMinimalCosetRep (Equiv.Perm.grassmannianGenSet n k) u} := by
  rw [minCosetReps_eq_isMinimalCosetRep (antitone_fundWeight n k)]
  have hset : {i : Fin (n - 1) | fundWeight n k (strand i) = fundWeight n k (strandSucc i)} =
      Equiv.Perm.grassmannianGenSet n k := by
    ext i
    rw [Set.mem_ofPred_eq, Equiv.Perm.mem_grassmannianGenSet_iff, fundWeight_apply,
      fundWeight_apply, val_strand, val_strandSucc]
    split_ifs <;> omega
  rw [hset]

end ParabolicSubgroupsAndQuotients

/-! ### Columns, Grassmannian coset representatives $u_I$, and simple-reflection action -/

section ColumnsAndGrassmannianReps

variable {n : ℕ}

/-- The Grassmannian permutation $u_I \in S_n$ attached to a column $I \subseteq \mathrm{Fin}\, n$,
mapping $\{0, \dots, |I| - 1\}$ in increasing order onto $I$ and $\{|I|, \dots, n - 1\}$ in
increasing order onto $I^c$. -/
noncomputable def uCol (I : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.grassmannianPerm I

theorem uCol_def (I : Finset (Fin n)) : uCol I = Equiv.Perm.grassmannianPerm I := (rfl)

/-- Value of `uCol I` on indices strictly below `I.card`. -/
theorem uCol_apply_lt (I : Finset (Fin n)) {a : Fin n} (ha : a.1 < I.card) :
    uCol I a = Equiv.Perm.sortedGet I ⟨a.1, ha⟩ :=
  Equiv.Perm.grassmannianPerm_apply_lt I ha

/-- Value of `uCol I` on indices at least `I.card`. -/
theorem uCol_apply_ge (I : Finset (Fin n)) {a : Fin n} (ha : I.card ≤ a.1) :
    uCol I a = Equiv.Perm.sortedGet Iᶜ
      ⟨a.1 - I.card, by rw [Finset.card_compl, Fintype.card_fin]; omega⟩ :=
  Equiv.Perm.grassmannianPerm_apply_ge I ha

@[simp]
theorem uCol_prefixImage (I : Finset (Fin n)) : (uCol I).prefixImage I.card = I :=
  Equiv.Perm.grassmannianPerm_prefixImage I

/-- `uCol` is injective on columns of equal cardinality. -/
theorem uCol_injective {I J : Finset (Fin n)} (hcard : I.card = J.card)
    (h : uCol I = uCol J) : I = J :=
  Equiv.Perm.grassmannianPerm_injective hcard h

/-- For `k ≤ n`, the Grassmannian permutation of the highest-weight column `hwCol n k` is `1`. -/
theorem uCol_hwCol {k : ℕ} (hk : k ≤ n) : uCol (hwCol n k) = 1 :=
  grassmannianPerm_hwCol hk

/-- Every `uCol I` is a minimal coset representative in $S_n^{\varpi_{|I|}}$. -/
theorem uCol_mem_minCosetReps (I : Finset (Fin n)) :
    uCol I ∈ minCosetReps (fundWeight n I.card) := by
  rw [minCosetReps_fundWeight_eq, Set.mem_ofPred_eq, uCol_def]
  exact Equiv.Perm.isMinimalCosetRep_grassmannianPerm I

/-- Acting by $u_I$ on the fundamental weight $\varpi_{|I|}$ yields the column indicator vector
$\vec{I}$. -/
@[simp]
theorem permActWeight_uCol_fundWeight (I : Finset (Fin n)) :
    HeckeAlgebra.permActWeight (uCol I) (fundWeight n I.card) = colVec I := by
  ext x
  rw [HeckeAlgebra.permActWeight_apply, fundWeight_apply, colVec_apply]
  have hiff : ((uCol I)⁻¹ x).1 < I.card ↔ x ∈ I := by
    conv_rhs => rw [← uCol_prefixImage I]
    exact Equiv.Perm.mem_prefixImage.symm
  by_cases hx : x ∈ I
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

/-- Left multiplication of a permutation by `w` acts on prefix images via `colAct w`. -/
theorem prefixImage_mul (w u : Equiv.Perm (Fin n)) (k : ℕ) :
    (w * u).prefixImage k = colAct w (u.prefixImage k) := by
  ext x
  rw [Equiv.Perm.mem_prefixImage, mem_colAct, Equiv.Perm.mem_prefixImage, mul_inv_rev,
    Equiv.Perm.mul_apply]

/-- Right multiplication by an element of $S_{n, \varpi_k}$ preserves the $k$-element prefix image
of any permutation. -/
theorem prefixImage_mul_of_mem_stabSubgroup_fundWeight {u v : Equiv.Perm (Fin n)} {k : ℕ}
    (hv : v ∈ stabSubgroup (fundWeight n k)) :
    (u * v).prefixImage k = u.prefixImage k := by
  rw [stabSubgroup_fundWeight_eq_parabolic] at hv
  have hv_inv := Equiv.Perm.mem_parabolic_grassmannianGenSet_iff.mp (inv_mem hv)
  ext x
  rw [Equiv.Perm.mem_prefixImage, Equiv.Perm.mem_prefixImage, mul_inv_rev, Equiv.Perm.mul_apply,
    ← hv_inv (u⁻¹ x)]

/-- Identification of Grassmannian minimal coset representatives: for $\ell \le n$,
$S_n^{\varpi_\ell} = \{u_I \mid I \in B(\varpi_\ell)\}$. -/
theorem sn_parabolic_quotients {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    minCosetReps (fundWeight n ℓ) =
      {u | ∃ I : Finset (Fin n), I.card = ℓ ∧ u = uCol I} := by
  rw [minCosetReps_fundWeight_eq]
  ext u
  simp only [Set.mem_ofPred_eq, uCol_def, Equiv.Perm.isMinimalCosetRep_grassmannian_iff hℓ u]

/-- Canonical bijection $I \mapsto u_I$ between columns $B(\varpi_\ell)$ (`Col n ℓ`) and minimal
coset representatives $S_n^{\varpi_\ell}$ for $\ell \le n$. -/
noncomputable def uColEquiv {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Col n ℓ ≃ minCosetReps (fundWeight n ℓ) where
  toFun I := ⟨uCol I.1, by have h := uCol_mem_minCosetReps I.1; rwa [I.2] at h⟩
  invFun u := ⟨u.1.prefixImage ℓ, by simp [hℓ]⟩
  left_inv I := Subtype.ext (by simpa only [I.2] using uCol_prefixImage I.1)
  right_inv u := Subtype.ext <| by
    have hu : (permCoxeterSystem n).IsMinimalCosetRep (Equiv.Perm.grassmannianGenSet n ℓ) u.1 := by
      simpa only [minCosetReps_fundWeight_eq, Set.mem_ofPred_eq] using u.2
    exact (Equiv.Perm.eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep hℓ hu).symm

@[simp]
theorem uColEquiv_apply {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Col n ℓ) :
    (uColEquiv hℓ I : Equiv.Perm (Fin n)) = uCol I.1 :=
  (rfl)

@[simp]
theorem uColEquiv_symm_apply {ℓ : ℕ} (hℓ : ℓ ≤ n) (u : minCosetReps (fundWeight n ℓ)) :
    ((uColEquiv hℓ).symm u : Finset (Fin n)) = u.1.prefixImage ℓ :=
  (rfl)

/-- The pairing $(\vec{E}, \alpha_j)$ equals $-1$ if and only if $j \notin E$ and $j + 1 \in E$. -/
theorem weightDot_colVec_simpleRoot_eq_neg_one_iff (E : Finset (Fin n)) (j : Fin (n - 1)) :
    HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = -1 ↔
      strand j ∉ E ∧ strandSucc j ∈ E := by
  rw [HeckeAlgebra.weightDot_simpleRoot, colVec_apply, colVec_apply]
  by_cases h1 : strand j ∈ E <;> by_cases h2 : strandSucc j ∈ E <;> simp [h1, h2]

/-- The pairing $(\vec{E}, \alpha_j)$ equals $1$ if and only if $j \in E$ and $j + 1 \notin E$. -/
theorem weightDot_colVec_simpleRoot_eq_one_iff (E : Finset (Fin n)) (j : Fin (n - 1)) :
    HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 1 ↔
      strand j ∈ E ∧ strandSucc j ∉ E := by
  rw [HeckeAlgebra.weightDot_simpleRoot, colVec_apply, colVec_apply]
  by_cases h1 : strand j ∈ E <;> by_cases h2 : strandSucc j ∈ E <;> simp [h1, h2]

/-- The pairing $(\vec{E}, \alpha_j)$ equals $0$ if and only if $j$ and $j + 1$ have the same
membership in $E$. -/
theorem weightDot_colVec_simpleRoot_eq_zero_iff (E : Finset (Fin n)) (j : Fin (n - 1)) :
    HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 0 ↔
      (strand j ∈ E ↔ strandSucc j ∈ E) := by
  rw [HeckeAlgebra.weightDot_simpleRoot, colVec_apply, colVec_apply]
  by_cases h1 : strand j ∈ E <;> by_cases h2 : strandSucc j ∈ E <;> simp [h1, h2]

/-- Comparison of $s_j E$ and $E$ in the column partial order via membership of $j, j + 1$ and the
root pairing $(\vec{E}, \alpha_j) \in \{-1, 1, 0\}$. -/
theorem sjE_comparison (E : Finset (Fin n)) (j : Fin (n - 1)) :
    (((Equiv.Perm.ColLE (colAct (transposition j) E) E ∧ colAct (transposition j) E ≠ E) ↔
        strand j ∉ E ∧ strandSucc j ∈ E) ∧
      ((strand j ∉ E ∧ strandSucc j ∈ E) ↔
        HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = -1)) ∧
    (((Equiv.Perm.ColLE E (colAct (transposition j) E) ∧ colAct (transposition j) E ≠ E) ↔
        strand j ∈ E ∧ strandSucc j ∉ E) ∧
      ((strand j ∈ E ∧ strandSucc j ∉ E) ↔
        HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 1)) ∧
    ((colAct (transposition j) E = E ↔ (strand j ∈ E ↔ strandSucc j ∈ E)) ∧
      ((strand j ∈ E ↔ strandSucc j ∈ E) ↔
        HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 0)) := by
  refine ⟨⟨colAct_transposition_lt_iff, (weightDot_colVec_simpleRoot_eq_neg_one_iff E j).symm⟩,
    ⟨?_, (weightDot_colVec_simpleRoot_eq_one_iff E j).symm⟩,
    ⟨colAct_transposition_eq_self_iff, (weightDot_colVec_simpleRoot_eq_zero_iff E j).symm⟩⟩
  rw [ne_comm]
  exact colAct_transposition_gt_iff

/-- In the column partial order, $s_j E \le E$ if and only if
$(\vec{E}, \alpha_j) \in \{0, -1\}$. -/
theorem colAct_transposition_le_iff_weightDot (E : Finset (Fin n)) (j : Fin (n - 1)) :
    Equiv.Perm.ColLE (colAct (transposition j) E) E ↔
      HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 0 ∨
        HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = -1 := by
  rw [colAct_transposition_le_iff, weightDot_colVec_simpleRoot_eq_zero_iff,
    weightDot_colVec_simpleRoot_eq_neg_one_iff]
  by_cases h1 : strand j ∈ E <;> by_cases h2 : strandSucc j ∈ E <;> simp [h1, h2]

/-- In the column partial order, $E \le s_j E$ if and only if $(\vec{E}, \alpha_j) \in \{0, 1\}$. -/
theorem colAct_transposition_ge_iff_weightDot (E : Finset (Fin n)) (j : Fin (n - 1)) :
    Equiv.Perm.ColLE E (colAct (transposition j) E) ↔
      HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 0 ∨
        HeckeAlgebra.weightDot (colVec E) (HeckeAlgebra.simpleRoot j) = 1 := by
  rw [colAct_transposition_ge_iff, weightDot_colVec_simpleRoot_eq_zero_iff,
    weightDot_colVec_simpleRoot_eq_one_iff]
  by_cases h1 : strand j ∈ E <;> by_cases h2 : strandSucc j ∈ E <;> simp [h1, h2]

/-- A simple reflection $s_j$ is a left descent of $u_E$ if and only if $j \notin E$ and
$j + 1 \in E$. -/
theorem isLeftDescent_uCol_iff (E : Finset (Fin n)) (j : Fin (n - 1)) :
    (permCoxeterSystem n).IsLeftDescent (uCol E) j ↔ strand j ∉ E ∧ strandSucc j ∈ E := by
  rw [isLeftDescent_permCoxeterSystem_iff]
  set a := (uCol E)⁻¹ (strand j)
  set b := (uCol E)⁻¹ (strandSucc j)
  have haE : strand j ∈ E ↔ a.1 < E.card := by
    conv_lhs => rw [← uCol_prefixImage E]
    exact Equiv.Perm.mem_prefixImage
  have hbE : strandSucc j ∈ E ↔ b.1 < E.card := by
    conv_lhs => rw [← uCol_prefixImage E]
    exact Equiv.Perm.mem_prefixImage
  have hua : uCol E a = strand j := by simp [a]
  have hub : uCol E b = strandSucc j := by simp [b]
  have hjlt : strand j < strandSucc j := Fin.lt_def.mpr (by simp)
  rw [haE, hbE]
  constructor
  · intro hba
    by_cases hb_lt : b.1 < E.card
    · refine ⟨fun ha_lt ↦ ?_, hb_lt⟩
      have hmono := Equiv.Perm.grassmannianPerm_strictMono_lt E hba ha_lt
      rw [← uCol_def, hua, hub] at hmono
      exact lt_asymm hjlt hmono
    · exfalso
      have hb_ge : E.card ≤ b.1 := not_lt.mp hb_lt
      have hmono := Equiv.Perm.grassmannianPerm_strictMono_ge E hba hb_ge
      rw [← uCol_def, hua, hub] at hmono
      exact lt_asymm hjlt hmono
  · rintro ⟨ha_nlt, hb_lt⟩
    exact Fin.lt_def.mpr (lt_of_lt_of_le hb_lt (not_lt.mp ha_nlt))

/-- Whenever $j \notin E$ and $j + 1 \in E$, the Grassmannian permutation $u_E$ has Coxeter length
at least $1$. -/
theorem length_uCol_pos_of_notMem_mem {E : Finset (Fin n)} {j : Fin (n - 1)}
    (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    1 ≤ (permCoxeterSystem n).length (uCol E) := by
  have hld := (isLeftDescent_uCol_iff E j).mpr ⟨h1, h2⟩
  have hlen := (permCoxeterSystem n).isLeftDescent_iff.mp hld
  omega

/-- Coxeter length of $s_j u_E$: equal to $\ell(u_E) - 1$ when $j \notin E$ and $j + 1 \in E$
(with $\ell(u_E) \ge 1$), and $\ell(u_E) + 1$ otherwise. -/
theorem length_transposition_mul_uCol (E : Finset (Fin n)) (j : Fin (n - 1)) :
    (permCoxeterSystem n).length (transposition j * uCol E) =
      if strand j ∉ E ∧ strandSucc j ∈ E then
        (permCoxeterSystem n).length (uCol E) - 1
      else
        (permCoxeterSystem n).length (uCol E) + 1 := by
  split_ifs with h
  · have hld := (isLeftDescent_uCol_iff E j).mpr h
    have hlen := (permCoxeterSystem n).isLeftDescent_iff.mp hld
    rw [permCoxeterSystem_simple] at hlen
    omega
  · have hnld : ¬ (permCoxeterSystem n).IsLeftDescent (uCol E) j := by
      rwa [isLeftDescent_uCol_iff]
    have hlen := (permCoxeterSystem n).not_isLeftDescent_iff.mp hnld
    rwa [permCoxeterSystem_simple] at hlen

/-- If $s_j E \neq E$, then left multiplication by $s_j$ sends $u_E$ to $u_{s_j E}$. -/
theorem transposition_mul_uCol_of_ne {E : Finset (Fin n)} {j : Fin (n - 1)}
    (hne : colAct (transposition j) E ≠ E) :
    transposition j * uCol E = uCol (colAct (transposition j) E) := by
  have hE : E.card ≤ n := by simpa using Finset.card_le_univ E
  have hdeodhar :=
    (Equiv.Perm.isMinimalCosetRep_grassmannianPerm E).simple_mul_or_exists_eq_mul_simple
      (permCoxeterSystem n) j
  rw [permCoxeterSystem_simple, ← uCol_def] at hdeodhar
  rcases hdeodhar with hmin | ⟨k, hk, heq⟩
  · have hcard : (colAct (transposition j) E).card = E.card := card_colAct (transposition j) E
    have hmin' : (permCoxeterSystem n).IsMinimalCosetRep
        (Equiv.Perm.grassmannianGenSet n (colAct (transposition j) E).card)
        (transposition j * uCol E) := hcard.symm ▸ hmin
    have h1 := Equiv.Perm.eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep
      (hcard.symm ▸ hE) hmin'
    rw [hcard, prefixImage_mul, uCol_prefixImage, ← uCol_def] at h1
    exact h1
  · exfalso
    rw [permCoxeterSystem_simple] at heq
    have hk_stab : transposition k ∈ stabSubgroup (fundWeight n E.card) := by
      rw [stabSubgroup_fundWeight_eq_parabolic, ← permCoxeterSystem_simple]
      exact (permCoxeterSystem n).simple_mem_parabolic hk
    have hpre := congrArg (fun w : Equiv.Perm (Fin n) ↦ w.prefixImage E.card) heq
    rw [prefixImage_mul, uCol_prefixImage, prefixImage_mul_of_mem_stabSubgroup_fundWeight hk_stab,
      uCol_prefixImage] at hpre
    exact hne hpre

/-- If $j \notin E$ and $j + 1 \in E$, then $u_E = s_j u_{s_j E}$ and
$\ell(u_E) = \ell(u_{s_j E}) + 1$. -/
theorem uCol_eq_transposition_mul_and_length {E : Finset (Fin n)} {j : Fin (n - 1)}
    (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    uCol E = transposition j * uCol (colAct (transposition j) E) ∧
      (permCoxeterSystem n).length (uCol E) =
        (permCoxeterSystem n).length (uCol (colAct (transposition j) E)) + 1 := by
  have hne : colAct (transposition j) E ≠ E := (colAct_transposition_lt_iff.mpr ⟨h1, h2⟩).2
  have hmul := transposition_mul_uCol_of_ne hne
  have hu : uCol E = transposition j * uCol (colAct (transposition j) E) := by
    rw [← hmul, ← mul_assoc, transposition_mul_self, one_mul]
  have hlen := length_transposition_mul_uCol E j
  have hpos := length_uCol_pos_of_notMem_mem h1 h2
  rw [hmul, ite_eq_left ⟨h1, h2⟩] at hlen
  exact ⟨hu, by omega⟩

private lemma exists_strand_eq_uCol_inv_of_eq {E : Finset (Fin n)} {j : Fin (n - 1)}
    (heq : colAct (transposition j) E = E) :
    ∃ k : Fin (n - 1), k ∈ Equiv.Perm.grassmannianGenSet n E.card ∧
      transposition j * uCol E = uCol E * transposition k ∧
      (uCol E)⁻¹ (strand j) = strand k := by
  have hE : E.card ≤ n := by simpa using Finset.card_le_univ E
  have hdeodhar :=
    (Equiv.Perm.isMinimalCosetRep_grassmannianPerm E).simple_mul_or_exists_eq_mul_simple
      (permCoxeterSystem n) j
  rw [permCoxeterSystem_simple, ← uCol_def] at hdeodhar
  rcases hdeodhar with hmin | ⟨k, hk, hcomm⟩
  · exfalso
    have h1 := Equiv.Perm.eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep hE hmin
    rw [prefixImage_mul, uCol_prefixImage, heq, ← uCol_def] at h1
    have htj : transposition j = 1 := mul_right_cancel (h1.trans (one_mul (uCol E)).symm)
    have hstr := congrArg (fun w : Equiv.Perm (Fin n) ↦ w (strand j)) htj
    simp only [transposition_apply_strand, Equiv.Perm.one_apply] at hstr
    exact strand_ne_strandSucc j hstr.symm
  · rw [permCoxeterSystem_simple] at hcomm
    refine ⟨k, hk, hcomm, ?_⟩
    have hnot_rd := (permCoxeterSystem n).isMinimalCosetRep_iff.mp
      (Equiv.Perm.isMinimalCosetRep_grassmannianPerm E) k hk
    rw [isRightDescent_permCoxeterSystem_iff, ← uCol_def] at hnot_rd
    have hlt : uCol E (strand k) < uCol E (strandSucc k) :=
      lt_of_le_of_ne (not_lt.mp hnot_rd) ((uCol E).injective.ne (strand_ne_strandSucc k))
    have himg : transposition j (uCol E (strand k)) = uCol E (strandSucc k) := by
      simpa only [Equiv.Perm.mul_apply, transposition_apply_strand] using
        congrArg (fun w : Equiv.Perm (Fin n) ↦ w (strand k)) hcomm
    rw [← himg, Fin.lt_def, val_transposition_apply] at hlt
    have hx_eq : (uCol E (strand k)).1 = j.1 := by split_ifs at hlt <;> omega
    have hu_eq : uCol E (strand k) = strand j := Fin.ext (by simp [hx_eq])
    rw [← hu_eq]
    simp

/-- When $s_j E = E$, the preimage $u_E^{-1}(j)$ is strictly less than $n - 1$. -/
theorem uCol_inv_strand_lt_pred_of_eq {E : Finset (Fin n)} {j : Fin (n - 1)}
    (heq : colAct (transposition j) E = E) :
    ((uCol E)⁻¹ (strand j)).1 < n - 1 := by
  obtain ⟨k, -, -, hk_eq⟩ := exists_strand_eq_uCol_inv_of_eq heq
  rw [hk_eq, val_strand]
  exact k.isLt

/-- If $s_j E = E$, then $s_j u_E = u_E s_k$ where $k = u_E^{-1}(j) < n - 1$, and $s_k$ lies in
the stabilizer subgroup $S_{n, \varpi_{|E|}}$ (`k ∈ grassmannianGenSet n E.card`). -/
theorem transposition_mul_uCol_of_eq {E : Finset (Fin n)} {j : Fin (n - 1)}
    (heq : colAct (transposition j) E = E) :
    let k : Fin (n - 1) := ⟨((uCol E)⁻¹ (strand j)).1, uCol_inv_strand_lt_pred_of_eq heq⟩
    transposition j * uCol E = uCol E * transposition k ∧
      k ∈ Equiv.Perm.grassmannianGenSet n E.card ∧
      transposition k ∈ stabSubgroup (fundWeight n E.card) := by
  obtain ⟨k', hk', hcomm, hk'_eq⟩ := exists_strand_eq_uCol_inv_of_eq heq
  dsimp only
  have hkk' : (⟨((uCol E)⁻¹ (strand j)).1, uCol_inv_strand_lt_pred_of_eq heq⟩ : Fin (n - 1)) =
      k' := Fin.ext (by simp [hk'_eq])
  rw [hkk']
  refine ⟨hcomm, hk', ?_⟩
  rw [stabSubgroup_fundWeight_eq_parabolic, ← permCoxeterSystem_simple]
  exact (permCoxeterSystem n).simple_mem_parabolic hk'

end ColumnsAndGrassmannianReps

/-! ### Strong Bruhat order and the tableau criterion -/

section BruhatOrder

variable {n : ℕ}

/-- Tableau criterion for strong Bruhat order on $S_n$: $u \le v$ in Bruhat order if and only if
$u[k]_\le \le v[k]_\le$ in the column partial order for all $1 \le k \le n$. -/
theorem bruhat_tableau_condition (u v : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → Equiv.Perm.ColLE (u.prefixImage k) (v.prefixImage k) := by
  rw [CoxeterSystem.bruhatLE_perm_iff_colLE]
  refine ⟨fun h k _ hkn ↦ h k hkn, fun h k hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Equiv.Perm.prefixImage_zero, Equiv.Perm.colLE_refl]
  · exact h k hkpos hkn

/-- Two equicardinal columns $L_1, L_2 \subseteq \mathrm{Fin}\, n$ satisfy $L_1 \le L_2$ in the
column partial order if and only if $u_{L_1} \le u_{L_2}$ in strong Bruhat order on $S_n$. -/
theorem colLE_iff_uCol_bruhatLE {L₁ L₂ : Finset (Fin n)} (hcard : L₁.card = L₂.card) :
    Equiv.Perm.ColLE L₁ L₂ ↔ (permCoxeterSystem n).BruhatLE (uCol L₁) (uCol L₂) := by
  rw [uCol_def, uCol_def, Equiv.Perm.grassmannianPerm_bruhatLE_iff hcard]

end BruhatOrder

end Papers.arxiv_2407_14652

end
