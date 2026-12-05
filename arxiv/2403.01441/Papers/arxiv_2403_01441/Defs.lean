module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.GroupTheory.SubgroupGrowth.AbelianZeta
public import PaperLib.GroupTheory.SubgroupGrowth.WohlfahrtFormula
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commuting Permutation Tuples, Normalized Counts, and Subgroup-Growth Preliminaries

Core definitions, algebraic bijections, log-concavity discriminants, and Section 2 subgroup-growth
identities for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of pairwise
commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024).

## Main declarations

- Commuting $\ell$-tuples and bijections: `Papers.arxiv_2403_01441.commutingPermTuples`,
  `Papers.arxiv_2403_01441.commutingPermTuplesHomEquiv`,
  `Papers.arxiv_2403_01441.commutingPermTuplesActionEquiv`,
  `Papers.arxiv_2403_01441.card_commutingPermTuples_eq_permHomCount`.
- Normalized counts and log-concavity discriminants:
  `Papers.arxiv_2403_01441.commutingPermNorm`, `Papers.arxiv_2403_01441.commutingPermNormNat`,
  `Papers.arxiv_2403_01441.commutingPermDiscr`,
  `Papers.arxiv_2403_01441.commutingPermDiscrNat`, `Papers.arxiv_2403_01441.IsException`.
- Subgroup-growth closed forms and bounds for $\mathbb{Z}^\ell$:
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_prime_pow_mul_prod`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_prime_pow_eq_div`,
  `Papers.arxiv_2403_01441.ratCast_subgroupGrowth_freeAbelian_prime_pow`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_two_index`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_three_index`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_four_index`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_six_index`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_le_pow_self`,
  `Papers.arxiv_2403_01441.pow_le_sigma_one_mul_pow_pred`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_le_two_mul_pow_pred`,
  `Papers.arxiv_2403_01441.subgroupGrowth_freeAbelian_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 1 (`main.tex:156–166, 207–222`): $C_{\ell,n}$, $N_\ell(n)$, bijections with
    $\mathrm{Hom}(\mathbb{Z}^\ell, S_n)$ and $\mathbb{Z}^\ell$-actions on `Fin n`, $\Delta_\ell(n)$,
    and exceptions.
  - Section 2 (`main.tex:466–485`): recurrence, multiplicativity, prime-power closed form, small
    evaluations ($n = 1, 2, 4$), and polynomial/divisor-sum bounds for $g_\ell(n)$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

/-! ### Section 1: Commuting $\ell$-Tuples in $S_n$ and Canonical Bijections -/

/-- The finite set $C_{\ell, n}$ of $\ell$-tuples $(\pi_1, \dots, \pi_\ell) \in S_n^\ell$ of
pairwise commuting permutations of `Fin n` (`main.tex:158–159`). -/
def commutingPermTuples (ℓ n : ℕ) : Finset (Fin ℓ → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ ∀ j k : Fin ℓ, π j * π k = π k * π j

/-- Definitional unfolding of `commutingPermTuples`. -/
theorem commutingPermTuples_def (ℓ n : ℕ) :
    commutingPermTuples ℓ n =
      Finset.univ.filter fun π ↦ ∀ j k : Fin ℓ, π j * π k = π k * π j := by
  rw [commutingPermTuples]

/-- Membership characterization for `commutingPermTuples ℓ n`. -/
@[simp, grind =]
theorem mem_commutingPermTuples_iff {ℓ n : ℕ} {π : Fin ℓ → Equiv.Perm (Fin n)} :
    π ∈ commutingPermTuples ℓ n ↔ ∀ j k : Fin ℓ, π j * π k = π k * π j := by
  simp [commutingPermTuples_def]

/-- `Commute` reformulation of membership in `commutingPermTuples ℓ n`. -/
theorem mem_commutingPermTuples_iff_commute {ℓ n : ℕ} {π : Fin ℓ → Equiv.Perm (Fin n)} :
    π ∈ commutingPermTuples ℓ n ↔ ∀ j k : Fin ℓ, Commute (π j) (π k) := by
  simp [Commute, SemiconjBy]

/-- At $\ell = 0$, $C_{0, n}$ contains the unique $0$-tuple, so $|C_{0, n}| = 1$. -/
@[simp, grind =]
theorem card_commutingPermTuples_zero_left (n : ℕ) : #(commutingPermTuples 0 n) = 1 := by
  have heq : commutingPermTuples 0 n = Finset.univ := by
    ext π
    simp only [mem_commutingPermTuples_iff, Finset.mem_univ, iff_true]
    intro j; exact Fin.elim0 j
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

/-- At $\ell = 1$, every $1$-tuple commutes with itself, so $|C_{1, n}| = |S_n| = n!$. -/
@[simp, grind =]
theorem card_commutingPermTuples_one_left (n : ℕ) :
    #(commutingPermTuples 1 n) = n.factorial := by
  have heq : commutingPermTuples 1 n = Finset.univ := by
    ext π
    simp only [mem_commutingPermTuples_iff, Finset.mem_univ, iff_true]
    intro j k
    rw [Subsingleton.elim j k]
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fin, pow_one]

private lemma list_prod_zpow_add_of_commute {G : Type*} [Group G] {ℓ : ℕ} {π : Fin ℓ → G}
    (hcomm : ∀ j k : Fin ℓ, Commute (π j) (π k)) (L : List (Fin ℓ)) (a b : Fin ℓ → ℤ) :
    (L.map fun i ↦ (π i) ^ (a i + b i)).prod =
      (L.map fun i ↦ (π i) ^ a i).prod * (L.map fun i ↦ (π i) ^ b i).prod := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, zpow_add, ih, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons]
    have hc : Commute ((π j) ^ b j) (L.map fun i ↦ (π i) ^ a i).prod :=
      Commute.list_prod_right _ _ fun g hg ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
        exact (hcomm j i).zpow_zpow (b j) (a i)
    calc
      (π j) ^ a j * (π j) ^ b j * ((L.map fun i ↦ (π i) ^ a i).prod *
          (L.map fun i ↦ (π i) ^ b i).prod)
        = (π j) ^ a j * ((π j) ^ b j * (L.map fun i ↦ (π i) ^ a i).prod) *
            (L.map fun i ↦ (π i) ^ b i).prod := by simp [mul_assoc]
      _ = (π j) ^ a j * ((L.map fun i ↦ (π i) ^ a i).prod * (π j) ^ b j) *
            (L.map fun i ↦ (π i) ^ b i).prod := by rw [hc.eq]
      _ = ((π j) ^ a j * (L.map fun i ↦ (π i) ^ a i).prod) *
            ((π j) ^ b j * (L.map fun i ↦ (π i) ^ b i).prod) := by simp [mul_assoc]

private lemma list_prod_eq_single {G : Type*} [Group G] {ℓ : ℕ} (L : List (Fin ℓ))
    (hnd : L.Nodup) (f : Fin ℓ → G) (j : Fin ℓ) (hj : j ∈ L)
    (h1 : ∀ i ∈ L, i ≠ j → f i = 1) :
    (L.map f).prod = f j := by
  induction L with
  | nil => cases hj
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hj with rfl | hjL
    · have hL1 : (L.map f).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact h1 i (List.mem_cons_of_mem _ hi) (fun h ↦ hnd.1 (h ▸ hi))
      rw [hL1, mul_one]
    · have ha1 : f a = 1 :=
        h1 a List.mem_cons_self (fun h ↦ hnd.1 (h ▸ hjL))
      rw [ha1, one_mul, ih hnd.2 hjL (fun i hi ↦ h1 i (List.mem_cons_of_mem _ hi))]

private def homOfCommutingTuple {G : Type*} [Group G] {ℓ : ℕ} (π : Fin ℓ → G)
    (hcomm : ∀ j k : Fin ℓ, Commute (π j) (π k)) :
    (Fin ℓ → Multiplicative ℤ) →* G where
  toFun v := ((List.finRange ℓ).map fun i ↦ (π i) ^ (Multiplicative.toAdd (v i) : ℤ)).prod
  map_one' := List.prod_eq_one fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; simp
  map_mul' u v := list_prod_zpow_add_of_commute hcomm (List.finRange ℓ) _ _

/-- The `i`-th standard basis generator of the free abelian group `Fin ℓ → Multiplicative ℤ`. -/
def freeAbelianGen (ℓ : ℕ) (i : Fin ℓ) : Fin ℓ → Multiplicative ℤ :=
  Pi.mulSingle (M := fun _ : Fin ℓ ↦ Multiplicative ℤ) i (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `freeAbelianGen`. -/
theorem freeAbelianGen_def (ℓ : ℕ) (i : Fin ℓ) :
    freeAbelianGen ℓ i =
      Pi.mulSingle (M := fun _ : Fin ℓ ↦ Multiplicative ℤ) i (Multiplicative.ofAdd (1 : ℤ)) := by
  rw [freeAbelianGen]

@[simp]
private lemma freeAbelianGen_same (ℓ : ℕ) (i : Fin ℓ) :
    freeAbelianGen ℓ i i = Multiplicative.ofAdd (1 : ℤ) := by
  simp [freeAbelianGen_def]

private lemma freeAbelianGen_of_ne (ℓ : ℕ) {i j : Fin ℓ} (hij : j ≠ i) :
    freeAbelianGen ℓ i j = 1 := by
  rw [freeAbelianGen_def, Pi.mulSingle_eq_of_ne hij]

private lemma pi_eq_list_prod_freeAbelianGen_zpow {ℓ : ℕ} (v : Fin ℓ → Multiplicative ℤ) :
    v = ((List.finRange ℓ).map fun i ↦
      (freeAbelianGen ℓ i) ^ (Multiplicative.toAdd (v i) : ℤ)).prod := by
  funext j
  have happ : ∀ L : List (Fin ℓ → Multiplicative ℤ), L.prod j = (L.map (· j)).prod := fun L ↦ by
    induction L with | nil => rfl | cons _ _ ih => simp [ih]
  rw [happ, List.map_map]
  have hsingle := list_prod_eq_single (List.finRange ℓ) (List.nodup_finRange ℓ)
    (fun i : Fin ℓ ↦ (freeAbelianGen ℓ i j) ^ (Multiplicative.toAdd (v i) : ℤ))
    j (List.mem_finRange j) fun i _ hij ↦ by
      rw [freeAbelianGen_of_ne ℓ hij.symm, one_zpow]
  change v j = (List.map (fun i ↦ (freeAbelianGen ℓ i j) ^ (Multiplicative.toAdd (v i) : ℤ))
    (List.finRange ℓ)).prod
  rw [hsingle, freeAbelianGen_same, ← ofAdd_zsmul, zsmul_one]
  simp

/-- Canonical bijection between $C_{\ell, n}$ (`commutingPermTuples ℓ n`) and group homomorphisms
$\mathrm{Hom}(\mathbb{Z}^\ell, S_n)$ (`(Fin ℓ → Multiplicative ℤ) →* Equiv.Perm (Fin n)`). -/
def commutingPermTuplesHomEquiv (ℓ n : ℕ) :
    ↥(commutingPermTuples ℓ n) ≃ ((Fin ℓ → Multiplicative ℤ) →* Equiv.Perm (Fin n)) where
  toFun π := homOfCommutingTuple π.1 (mem_commutingPermTuples_iff_commute.mp π.2)
  invFun φ := ⟨fun j ↦ φ (freeAbelianGen ℓ j),
    mem_commutingPermTuples_iff.mpr fun j k ↦ by
      rw [← map_mul, ← map_mul, mul_comm]⟩
  left_inv π := Subtype.ext <| funext fun j ↦ by
    change ((List.finRange ℓ).map fun i ↦
      (π.1 i) ^ (Multiplicative.toAdd (freeAbelianGen ℓ j i) : ℤ)).prod = π.1 j
    rw [list_prod_eq_single (List.finRange ℓ) (List.nodup_finRange ℓ) _ j (List.mem_finRange j)]
    · simp
    · intro i _ hij; rw [freeAbelianGen_of_ne ℓ hij]; simp
  right_inv φ := MonoidHom.ext fun v ↦ by
    change ((List.finRange ℓ).map fun i ↦
      (φ (freeAbelianGen ℓ i)) ^ (Multiplicative.toAdd (v i) : ℤ)).prod = φ v
    have hv := congrArg φ (pi_eq_list_prod_freeAbelianGen_zpow v)
    rw [map_list_prod, List.map_map] at hv
    refine (hv.trans (congrArg List.prod (List.map_congr_left fun i _ ↦ ?_))).symm
    exact map_zpow φ _ _

/-- Evaluation of `(commutingPermTuplesHomEquiv ℓ n).symm φ` at coordinate `j`. -/
@[simp, grind =]
theorem commutingPermTuplesHomEquiv_symm_apply (ℓ n : ℕ)
    (φ : (Fin ℓ → Multiplicative ℤ) →* Equiv.Perm (Fin n)) (j : Fin ℓ) :
    ((commutingPermTuplesHomEquiv ℓ n).symm φ).1 j = φ (freeAbelianGen ℓ j) := by
  rw [commutingPermTuplesHomEquiv]; rfl

/-- Evaluation of `commutingPermTuplesHomEquiv ℓ n π` on standard basis generator `j`. -/
@[simp, grind =]
theorem commutingPermTuplesHomEquiv_apply_freeAbelianGen (ℓ n : ℕ)
    (π : ↥(commutingPermTuples ℓ n)) (j : Fin ℓ) :
    commutingPermTuplesHomEquiv ℓ n π (freeAbelianGen ℓ j) = π.1 j := by
  have h := (commutingPermTuplesHomEquiv ℓ n).left_inv π
  exact congrFun (congrArg Subtype.val h) j

/-- Canonical bijection between homomorphisms `G →* Equiv.Perm X` and group actions `MulAction G X`,
specialized in `commutingPermTuplesActionEquiv` to $G = \mathbb{Z}^\ell$ on `Fin n`. -/
def mulActionEquivPermHom (G X : Type*) [Group G] :
    (G →* Equiv.Perm X) ≃ MulAction G X where
  toFun φ := MulAction.compHom X φ
  invFun act := @MulAction.toPermHom G X _ act
  left_inv φ := by ext g x; rfl
  right_inv act := by
    cases act
    congr

/-- Canonical bijection between $C_{\ell, n}$ (`commutingPermTuples ℓ n`) and group actions of
$\mathbb{Z}^\ell$ (`Fin ℓ → Multiplicative ℤ`) on the $n$-element set `Fin n`. -/
def commutingPermTuplesActionEquiv (ℓ n : ℕ) :
    ↥(commutingPermTuples ℓ n) ≃ MulAction (Fin ℓ → Multiplicative ℤ) (Fin n) :=
  (commutingPermTuplesHomEquiv ℓ n).trans (mulActionEquivPermHom _ _)

/-- Exact identity $|C_{\ell, n}| = |\mathrm{Hom}(\mathbb{Z}^\ell, S_n)|$ (`Group.permHomCount`). -/
theorem card_commutingPermTuples_eq_permHomCount (ℓ n : ℕ) :
    #(commutingPermTuples ℓ n) = Group.permHomCount (Fin ℓ → Multiplicative ℤ) n := by
  rw [Group.permHomCount_def, ← Nat.card_congr (commutingPermTuplesHomEquiv ℓ n),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Normalized Counts $N_\ell(n)$ and Log-Concavity Discriminants $\Delta_\ell(n)$ -/

/-- The normalized commuting-tuple count $N_\ell(n) := |C_{\ell, n}| / |S_n| \in \mathbb{Q}$,
defined uniformly for all $\ell, n \in \mathbb{N}$ (with $|S_n| = n! > 0$). -/
def commutingPermNorm (ℓ n : ℕ) : ℚ :=
  (#(commutingPermTuples ℓ n) : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `commutingPermNorm`. -/
theorem commutingPermNorm_def (ℓ n : ℕ) :
    commutingPermNorm ℓ n = (#(commutingPermTuples ℓ n) : ℚ) / (n.factorial : ℚ) := by
  rw [commutingPermNorm]

/-- Natural-number normalized count $N_\ell(n) := |C_{\ell, n}| / n! \in \mathbb{N}$ (shown in
`BryanFulman.lean` to divide evenly with zero remainder for every $\ell \ge 1$ and $n \ge 0$). -/
def commutingPermNormNat (ℓ n : ℕ) : ℕ :=
  #(commutingPermTuples ℓ n) / n.factorial

/-- Definitional unfolding of `commutingPermNormNat`. -/
theorem commutingPermNormNat_def (ℓ n : ℕ) :
    commutingPermNormNat ℓ n = #(commutingPermTuples ℓ n) / n.factorial := by
  rw [commutingPermNormNat]

/-- Bridge from `commutingPermNorm` to `Group.permHomCount`:
`N_ℓ(n) = permHomCount (Fin ℓ → Multiplicative ℤ) n / n!`. -/
theorem commutingPermNorm_eq_permHomCount_div (ℓ n : ℕ) :
    commutingPermNorm ℓ n =
      (Group.permHomCount (Fin ℓ → Multiplicative ℤ) n : ℚ) / (n.factorial : ℚ) := by
  rw [commutingPermNorm_def, card_commutingPermTuples_eq_permHomCount]

/-- Base evaluation $N_\ell(0) = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNorm_zero_right (ℓ : ℕ) : commutingPermNorm ℓ 0 = 1 := by
  rw [commutingPermNorm_eq_permHomCount_div, Group.permHomCount_zero, Nat.factorial_zero]
  norm_num

/-- Base evaluation $N_\ell(1) = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNorm_one_right (ℓ : ℕ) : commutingPermNorm ℓ 1 = 1 := by
  rw [commutingPermNorm_eq_permHomCount_div, Group.permHomCount_one, Nat.factorial_one]
  norm_num

/-- At $\ell = 0$, $N_0(n) = 1 / n!$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNorm_zero_left (n : ℕ) :
    commutingPermNorm 0 n = 1 / (n.factorial : ℚ) := by
  rw [commutingPermNorm_def, card_commutingPermTuples_zero_left, Nat.cast_one]

/-- At $\ell = 1$, $N_1(n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNorm_one_left (n : ℕ) : commutingPermNorm 1 n = 1 := by
  rw [commutingPermNorm_def, card_commutingPermTuples_one_left,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Natural-number base evaluation $N_\ell(0) = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNormNat_zero_right (ℓ : ℕ) : commutingPermNormNat ℓ 0 = 1 := by
  rw [commutingPermNormNat_def, card_commutingPermTuples_eq_permHomCount,
    Group.permHomCount_zero, Nat.factorial_zero, Nat.div_one]

/-- Natural-number base evaluation $N_\ell(1) = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNormNat_one_right (ℓ : ℕ) : commutingPermNormNat ℓ 1 = 1 := by
  rw [commutingPermNormNat_def, card_commutingPermTuples_eq_permHomCount,
    Group.permHomCount_one, Nat.factorial_one, Nat.div_one]

/-- Natural-number evaluation $N_1(n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem commutingPermNormNat_one_left (n : ℕ) : commutingPermNormNat 1 n = 1 := by
  rw [commutingPermNormNat_def, card_commutingPermTuples_one_left,
    Nat.div_self (Nat.factorial_pos n)]

/-- `commutingPermNorm ℓ n` is strictly positive for all $\ell, n \in \mathbb{N}$ (since the
all-identity tuple always belongs to $C_{\ell, n}$). -/
theorem commutingPermNorm_pos (ℓ n : ℕ) : 0 < commutingPermNorm ℓ n := by
  have hmem : (fun _ : Fin ℓ ↦ (1 : Equiv.Perm (Fin n))) ∈ commutingPermTuples ℓ n := by
    simp
  have hcard : 0 < #(commutingPermTuples ℓ n) := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [commutingPermNorm_def]
  exact div_pos (Nat.cast_pos.mpr hcard) (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- The log-concavity discriminant $\Delta_\ell(n) := N_\ell(n)^2 - N_\ell(n - 1) N_\ell(n + 1)$
over $\mathbb{Q}$ (`0` at $n = 0$, matching `logConcaveDiscr`). -/
def commutingPermDiscr (ℓ n : ℕ) : ℚ :=
  logConcaveDiscr (commutingPermNorm ℓ) n

/-- Definitional unfolding of `commutingPermDiscr`. -/
theorem commutingPermDiscr_def (ℓ n : ℕ) :
    commutingPermDiscr ℓ n = logConcaveDiscr (commutingPermNorm ℓ) n := by
  rw [commutingPermDiscr]

/-- Explicit difference formula for `commutingPermDiscr ℓ n` when $1 \le n$. -/
theorem commutingPermDiscr_of_one_le (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    commutingPermDiscr ℓ n =
      commutingPermNorm ℓ n ^ 2 - commutingPermNorm ℓ (n - 1) * commutingPermNorm ℓ (n + 1) :=
  logConcaveDiscr_of_one_le (commutingPermNorm ℓ) hn

/-- Integer log-concavity discriminant $\Delta_\ell(n) := N_\ell(n)^2 - N_\ell(n - 1) N_\ell(n + 1)$
over $\mathbb{Z}$ for `commutingPermNormNat ℓ`. -/
def commutingPermDiscrNat (ℓ n : ℕ) : ℤ :=
  natLogConcaveDiscr (commutingPermNormNat ℓ) n

/-- Definitional unfolding of `commutingPermDiscrNat`. -/
theorem commutingPermDiscrNat_def (ℓ n : ℕ) :
    commutingPermDiscrNat ℓ n = natLogConcaveDiscr (commutingPermNormNat ℓ) n := by
  rw [commutingPermDiscrNat]

/-- A pair $(n, \ell)$ is an **exception** (`main.tex:220–222`) if $\Delta_\ell(n) < 0$
(equivalently, $\{N_\ell(k)\}_k$ is strictly log-convex at $n$, requiring $1 \le n$). -/
def IsException (n ℓ : ℕ) : Prop :=
  commutingPermDiscr ℓ n < 0

/-- Definitional unfolding of `IsException`. -/
theorem isException_def (n ℓ : ℕ) : IsException n ℓ = (commutingPermDiscr ℓ n < 0) := by
  rw [IsException]

/-- Equivalence between `IsException n ℓ` and `IsStrictLogConvexAt (commutingPermNorm ℓ) n`. -/
@[simp, grind =]
theorem isException_iff (n ℓ : ℕ) :
    IsException n ℓ ↔ IsStrictLogConvexAt (commutingPermNorm ℓ) n := by
  rw [isException_def, commutingPermDiscr_def, logConcaveDiscr_neg_iff]

/-! ### Section 2: Subgroup-Growth Closed Forms and Sharp Polynomial Bounds -/

private lemma subgroupGrowth_freeAbelian_prime_pow_succ_succ (ℓ m : ℕ) {p : ℕ} (hp : p.Prime) :
    Group.subgroupGrowth (Fin (ℓ + 1) → Multiplicative ℤ) (p ^ (m + 1)) =
      Group.subgroupGrowth (Fin (ℓ + 1) → Multiplicative ℤ) (p ^ m) +
        p ^ (m + 1) * Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ (m + 1)) := by
  rw [Group.subgroupGrowth_freeAbelian_prime_pow_succ ℓ hp (m + 1),
    Finset.sum_range_succ, ← Group.subgroupGrowth_freeAbelian_prime_pow_succ ℓ hp m]

private lemma prod_Icc_prime_pow_shift (p ℓ m : ℕ) :
    ∏ j ∈ Finset.Icc 1 (m + 1), (p ^ (ℓ + j - 1) - 1) =
      (p ^ ℓ - 1) * ∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + 1 + j - 1) - 1) := by
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Nat.add_sub_cancel]; congr 1
  refine Finset.prod_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
      by rw [Finset.mem_Icc] at hi; omega⟩, Nat.add_sub_cancel i 1⟩) fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; rw [show ℓ + j - 1 = ℓ + 1 + (j - 1) - 1 by omega]

private lemma prod_Icc_prime_pow_sub_one_pos {p : ℕ} (hp : p.Prime) (m : ℕ) :
    0 < ∏ j ∈ Finset.Icc 1 m, (p ^ j - 1) :=
  Finset.prod_pos fun j hj ↦ by
    have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    have := le_trans hp.two_le (Nat.le_self_pow hj1 p); omega

/-- Clear-denominator prime-power closed form `g_ℓ(p^m) * ∏_{j=1}^m (p^j - 1) =
∏_{j=1}^m (p^(ℓ + j - 1) - 1)` for `p` prime and all `ℓ m : ℕ` (`main.tex:474–476`). -/
theorem subgroupGrowth_freeAbelian_prime_pow_mul_prod {p : ℕ} (hp : p.Prime) (ℓ m : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) *
        (∏ j ∈ Finset.Icc 1 m, (p ^ j - 1)) =
      ∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1) := by
  induction ℓ generalizing m with
  | zero =>
    cases m with
    | zero => simp [Group.subgroupGrowth_one]
    | succ m =>
      have hp2 : 2 ≤ p ^ (m + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
      rw [Group.subgroupGrowth_freeAbelian_zero_of_two_le hp2, zero_mul,
        prod_Icc_prime_pow_shift p 0 m, pow_zero, Nat.sub_self, zero_mul]
  | succ ℓ ihℓ =>
    induction m with
    | zero => simp [Group.subgroupGrowth_one]
    | succ m ihm =>
      have hD := Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) (fun j ↦ p ^ j - 1)
      rw [subgroupGrowth_freeAbelian_prime_pow_succ_succ ℓ m hp, add_mul,
        show Group.subgroupGrowth (Fin (ℓ + 1) → Multiplicative ℤ) (p ^ m) *
            (∏ j ∈ Finset.Icc 1 (m + 1), (p ^ j - 1)) =
          (∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + 1 + j - 1) - 1)) * (p ^ (m + 1) - 1) by
            rw [hD, ← mul_assoc, ihm],
        show p ^ (m + 1) * Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ (m + 1)) *
            (∏ j ∈ Finset.Icc 1 (m + 1), (p ^ j - 1)) =
          (∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + 1 + j - 1) - 1)) * (p ^ (m + 1) * (p ^ ℓ - 1)) by
            rw [mul_assoc, ihℓ (m + 1), prod_Icc_prime_pow_shift p ℓ m]; ring,
        ← mul_add, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m),
        show ℓ + 1 + (m + 1) - 1 = ℓ + m + 1 by omega]; congr 1
      have hpm : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp.pos
      have hpℓ : 1 ≤ p ^ ℓ := Nat.one_le_pow _ _ hp.pos
      have hmul : p ^ (m + 1) * p ^ ℓ = p ^ (ℓ + m + 1) := by rw [← pow_add]; congr 1; omega
      have hle : p ^ (m + 1) ≤ p ^ (m + 1) * p ^ ℓ := Nat.le_mul_of_pos_right _ hpℓ
      have : (p : ℤ) ^ (m + 1) * (p : ℤ) ^ ℓ = (p : ℤ) ^ (ℓ + m + 1) := by exact_mod_cast hmul
      zify [hpm, hpℓ, hle, le_trans hpm (hmul ▸ hle)]; linarith

/-- Exact `ℕ`-division formula for `g_ℓ(p^m)` (`p` prime, all `ℓ m : ℕ`). -/
theorem subgroupGrowth_freeAbelian_prime_pow_eq_div {p : ℕ} (hp : p.Prime) (ℓ m : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) =
      (∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1)) / (∏ j ∈ Finset.Icc 1 m, (p ^ j - 1)) := by
  rw [← subgroupGrowth_freeAbelian_prime_pow_mul_prod hp ℓ m,
    Nat.mul_div_cancel _ (prod_Icc_prime_pow_sub_one_pos hp m)]

/-- Rational closed form for `g_ℓ(p^m)` (`p` prime, all `ℓ m : ℕ`, `main.tex:474–476`). -/
theorem ratCast_subgroupGrowth_freeAbelian_prime_pow {p : ℕ} (hp : p.Prime) (ℓ m : ℕ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) : ℚ) =
      (∏ j ∈ Finset.Icc 1 m, ((p : ℚ) ^ (ℓ + j - 1) - 1)) /
        (∏ j ∈ Finset.Icc 1 m, ((p : ℚ) ^ j - 1)) := by
  have hc : ∀ k : ℕ, ((p ^ k - 1 : ℕ) : ℚ) = (p : ℚ) ^ k - 1 := fun k ↦ by
    rw [Nat.cast_sub (Nat.one_le_pow k p hp.pos), Nat.cast_pow, Nat.cast_one]
  have hD : ((∏ j ∈ Finset.Icc 1 m, (p ^ j - 1) : ℕ) : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, ((p : ℚ) ^ j - 1) := by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ hc j
  have hN : ((∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1) : ℕ) : ℚ) =
      ∏ j ∈ Finset.Icc 1 m, ((p : ℚ) ^ (ℓ + j - 1) - 1) := by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ hc (ℓ + j - 1)
  rw [← hD, ← hN, eq_div_iff (Nat.cast_ne_zero.mpr (prod_Icc_prime_pow_sub_one_pos hp m).ne'),
    ← Nat.cast_mul, subgroupGrowth_freeAbelian_prime_pow_mul_prod hp ℓ m]

/-- Index-`2` sublattice count: `g_ℓ(2) = 2 ^ ℓ - 1` for all `ℓ : ℕ` (`main.tex:478`). -/
theorem subgroupGrowth_freeAbelian_two_index (ℓ : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 2 = 2 ^ ℓ - 1 := by
  simpa using subgroupGrowth_freeAbelian_prime_pow_mul_prod Nat.prime_two ℓ 1

/-- Clear-denominator index-`3` sublattice count: `2 * g_ℓ(3) = 3 ^ ℓ - 1` for all `ℓ : ℕ`. -/
theorem two_mul_subgroupGrowth_freeAbelian_three_index (ℓ : ℕ) :
    2 * Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 3 = 3 ^ ℓ - 1 := by
  simpa [mul_comm] using subgroupGrowth_freeAbelian_prime_pow_mul_prod Nat.prime_three ℓ 1

/-- Index-`3` sublattice count: `g_ℓ(3) = (3 ^ ℓ - 1) / 2` for all `ℓ : ℕ`. -/
theorem subgroupGrowth_freeAbelian_three_index (ℓ : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 3 = (3 ^ ℓ - 1) / 2 := by
  rw [← two_mul_subgroupGrowth_freeAbelian_three_index ℓ, Nat.mul_div_right _ (by decide)]

/-- Clear-denominator index-`4` sublattice count: `3 * g_ℓ(4) = (2^ℓ - 1) * (2^(ℓ+1) - 1)`. -/
theorem three_mul_subgroupGrowth_freeAbelian_four_index (ℓ : ℕ) :
    3 * Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 4 = (2 ^ ℓ - 1) * (2 ^ (ℓ + 1) - 1) := by
  have h := subgroupGrowth_freeAbelian_prime_pow_mul_prod Nat.prime_two ℓ 2
  rw [show 2 ^ 2 = 4 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    show (2 ^ 1 - 1) * (2 ^ 2 - 1) = 3 by decide, Nat.add_sub_cancel,
    show ℓ + 2 - 1 = ℓ + 1 by omega, mul_comm] at h; exact h

/-- Index-`4` sublattice count: `g_ℓ(4) = (2 ^ ℓ - 1) * (2 ^ (ℓ + 1) - 1) / 3` (`main.tex:478`). -/
theorem subgroupGrowth_freeAbelian_four_index (ℓ : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 4 = (2 ^ ℓ - 1) * (2 ^ (ℓ + 1) - 1) / 3 := by
  rw [← three_mul_subgroupGrowth_freeAbelian_four_index ℓ, Nat.mul_div_right _ (by decide)]

/-- Index-`6` sublattice count: `g_ℓ(6) = (2 ^ ℓ - 1) * ((3 ^ ℓ - 1) / 2)` for all `ℓ : ℕ`. -/
theorem subgroupGrowth_freeAbelian_six_index (ℓ : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 6 = (2 ^ ℓ - 1) * ((3 ^ ℓ - 1) / 2) := by
  rw [show (6 : ℕ) = 2 * 3 by rfl,
    Group.subgroupGrowth_freeAbelian_mul_of_coprime ℓ (by decide : Nat.Coprime 2 3),
    subgroupGrowth_freeAbelian_two_index, subgroupGrowth_freeAbelian_three_index]

private lemma subgroupGrowth_freeAbelian_prime_pow_le {p : ℕ} (hp : p.Prime) (ℓ m : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) ≤ (p ^ m) ^ ℓ := by
  have hprod : ∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1) ≤
      ∏ j ∈ Finset.Icc 1 m, (p ^ ℓ * (p ^ j - 1)) :=
    Finset.prod_le_prod fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hp2 : 2 * p ^ (j - 1) ≤ p ^ j := by
        conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
        exact Nat.mul_le_mul_right _ hp.two_le
      have h1 : 1 ≤ p ^ (j - 1) := Nat.one_le_pow _ _ hp.pos
      calc p ^ (ℓ + j - 1) - 1 ≤ p ^ (ℓ + (j - 1)) := by
            rw [show ℓ + j - 1 = ℓ + (j - 1) by omega]; exact Nat.sub_le _ _
        _ = p ^ ℓ * p ^ (j - 1) := pow_add _ _ _
        _ ≤ p ^ ℓ * (p ^ j - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    ← subgroupGrowth_freeAbelian_prime_pow_mul_prod hp ℓ m, ← pow_mul, mul_comm ℓ m, pow_mul]
    at hprod
  exact Nat.le_of_mul_le_mul_right hprod (prod_Icc_prime_pow_sub_one_pos hp m)

/-- Sharp polynomial upper bound `g_ℓ(n) ≤ n ^ ℓ` valid for all `ℓ n : ℕ` (`main.tex:481`). -/
theorem subgroupGrowth_freeAbelian_le_pow_self (ℓ n : ℕ) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n ≤ n ^ ℓ := by
  by_cases hn : n = 0; · subst hn; rw [Group.subgroupGrowth_zero]; exact Nat.zero_le _
  rw [Group.subgroupGrowth_freeAbelian_eq_prod_primeFactors ℓ hn]
  exact (Finset.prod_le_prod fun p hp ↦
    subgroupGrowth_freeAbelian_prime_pow_le (Nat.prime_of_mem_primeFactors hp) ℓ _).trans_eq <| by
    rw [Finset.prod_pow, (Nat.prod_primeFactors_pow_factorization hn).symm]

/-- Divisor-sum bound `n ^ ℓ ≤ ArithmeticFunction.sigma 1 n * n ^ (ℓ - 1)` (`main.tex:481`). -/
theorem pow_le_sigma_one_mul_pow_pred {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    n ^ ℓ ≤ ArithmeticFunction.sigma 1 n * n ^ (ℓ - 1) := by
  have hn_le : n ≤ ArithmeticFunction.sigma 1 n := by
    simp only [ArithmeticFunction.sigma_apply, pow_one]
    exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self n (by omega))
  calc n ^ ℓ = n * n ^ (ℓ - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    _ ≤ ArithmeticFunction.sigma 1 n * n ^ (ℓ - 1) := Nat.mul_le_mul_right _ hn_le

/-- Rank-`2` comparison bound `g_ℓ(n) ≤ g_2(n) * n ^ (ℓ - 1)` for `1 ≤ ℓ` and `1 ≤ n`. -/
theorem subgroupGrowth_freeAbelian_le_two_mul_pow_pred {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n ≤
      Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) n * n ^ (ℓ - 1) :=
  (subgroupGrowth_freeAbelian_le_pow_self ℓ n).trans <| by
    rw [Group.subgroupGrowth_freeAbelian_two]; exact pow_le_sigma_one_mul_pow_pred hℓ hn

/-- Combined subgroup-growth chain
$n^{\ell - 1} \le g_\ell(n) \le n^\ell \le \sigma(n) n^{\ell - 1}$ for `2 ≤ ℓ` and `1 ≤ n`. -/
theorem subgroupGrowth_freeAbelian_bounds {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) :
    n ^ (ℓ - 1) ≤ Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n ∧
      Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n ≤ n ^ ℓ ∧
      n ^ ℓ ≤ ArithmeticFunction.sigma 1 n * n ^ (ℓ - 1) :=
  ⟨Group.pow_pred_le_subgroupGrowth_freeAbelian (by omega) (by omega),
    subgroupGrowth_freeAbelian_le_pow_self ℓ n,
    pow_le_sigma_one_mul_pow_pred (by omega) hn⟩

end Papers.arxiv_2403_01441
