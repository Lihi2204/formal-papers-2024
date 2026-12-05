module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Pavol Zlatoš, "Schur
   ultrafilters and Bohr compactifications of topological groups", arXiv:2409.07280,
   https://arxiv.org/abs/2409.07280, DOI: https://doi.org/10.1007/s11856-026-2933-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.Order.Filter.WeakPPoint
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2409_07280.SchurAlgebra
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Zorn

/-!
# Combinatorial Properties of Schur Ultrafilters, P-Points, and Selective Ultrafilters

This module formalizes the combinatorial results of Section 3 of
`arXiv:2409.07280` (Serhii Bardyla and Pavol Zlatoš, *Schur ultrafilters and Bohr
compactifications of topological groups*) under standard Lean axioms.

## Main declarations

- `katetov_three_coloring`: Katětov's three-coloring theorem for fixed-point-free self-maps.
- `exists_mem_encard_inter_leftMulSet_le_one`, `exists_mem_encard_mul_gt_of_isFree_of_isSchur`,
  `exists_mem_encard_mul_gt_of_commGroup`,
  `not_forall_isSchur_exists_mem_encard_mul_gt_multiplicative_int`: unboundedness of multiplier
  fibers for free Schur ultrafilters and necessity of freeness on `Multiplicative ℤ`.
- `IsCountablePartition`, `IsCountablePPoint`, `IsCountableSelective`, `isCountablePPoint_nat_iff`,
  `isCountableSelective_nat_iff`: countable partition hierarchy and `ℕ` equivalences.
- `not_isWeakPPoint_mul_of_isFree`, `not_isCountablePPoint_mul_of_isFree`,
  `not_isWeakPPoint_of_isFree_of_isIdempotentElem`, `not_isCountablePPoint_of_isInfinitarySchur`,
  `finite_inter_leftMulSet_nonempty`, `not_isCountableSelective_of_isFree_of_isSchur`:
  non-weak-P-point, non-P-point, and non-selective theorems on countable groups.
- `ExistsFreeNonInfinitarySchur`, `ExistsFreeSchurPPointInt`,
  `existsFreeSchurPPointInt_imp_existsFreeNonInfinitarySchur`: open problems and implication.

## Source correspondence

- Section 3: Katětov's theorem, Claim,
  Proposition, Corollary (`\label{nice}`, repaired with `u.IsFree`),
  weak P-point / P-point / selective definitions, Proposition,
  Claim, Proposition, and Problems.

## Formalization Notes

- Corollary omits the freeness hypothesis `u.IsFree` on `u`; on
  `Multiplicative ℤ` the principal identity ultrafilter `pure 1` is Schur yet `{1} ∈ pure 1` has
  multiplier fiber cardinality `1 ≤ n` for every `n ≥ 1`
  (`not_forall_isSchur_exists_mem_encard_mul_gt_multiplicative_int`).
-/

public section

namespace Papers.arxiv_2409_07280

open Filter Topology
open scoped Pointwise

universe u v

/-! ### Katětov's three-coloring theorem -/

private def orbitRel {X : Type u} (f : X → X) (x y : X) : Prop := ∃ m n : ℕ, f^[m] x = f^[n] y

private def orbitSetoid {X : Type u} (f : X → X) : Setoid X where
  r := orbitRel f
  iseqv :=
    { refl := fun _ => ⟨0, 0, rfl⟩
      symm := fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
      trans := fun ⟨a, b, hab⟩ ⟨c, d, hcd⟩ => ⟨a + c, b + d, by
        rw [add_comm, Function.iterate_add_apply, hab, ← Function.iterate_add_apply, add_comm c b,
          Function.iterate_add_apply, hcd, ← Function.iterate_add_apply]⟩ }

private noncomputable def orbitRep {X : Type u} (f : X → X) (x : X) : X :=
  @Quotient.out X (orbitSetoid f) (Quotient.mk (orbitSetoid f) x)

private lemma orbitRel_rep {X : Type u} (f : X → X) (x : X) : orbitRel f x (orbitRep f x) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid f) x)).symm

private lemma orbitRep_apply {X : Type u} (f : X → X) (x : X) : orbitRep f (f x) = orbitRep f x :=
  congrArg (@Quotient.out X (orbitSetoid f)) (Quotient.sound (⟨0, 1, rfl⟩ : orbitRel f (f x) x))

private lemma exists_orbit_period {X : Type u} {f : X → X} {r : X}
    (hnot : ¬ Function.Injective fun n : ℕ => f^[n] r) :
    ∃ p k : ℕ, 0 < k ∧ f^[p + k] r = f^[p] r := by
  rw [Function.Injective] at hnot; push Not at hnot
  obtain ⟨a, b, hab, hne⟩ := hnot
  rcases lt_trichotomy a b with h | rfl | h
  · exact ⟨a, b - a, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le]; exact hab.symm⟩
  · exact absurd rfl hne
  · exact ⟨b, a - b, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le]; exact hab⟩

private lemma exists_iterate_mem_cycle {X : Type u} {f : X → X} {r x : X} {p k : ℕ}
    (hk_pos : 0 < k) (hk_eq : f^[p + k] r = f^[p] r) (hrel : orbitRel f x r) :
    ∃ m : ℕ, ∃ j < k, f^[j] (f^[p] r) = f^[m] x := by
  obtain ⟨m₀, n₀, hmn⟩ := hrel
  refine ⟨p + m₀, n₀ % k, Nat.mod_lt _ hk_pos, ?_⟩
  have hper : f^[k] (f^[p] r) = f^[p] r := by
    rw [← Function.iterate_add_apply, add_comm]; exact hk_eq
  have hmod : ∀ q : ℕ, f^[k * q + n₀ % k] (f^[p] r) = f^[n₀ % k] (f^[p] r) := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k * (q + 1) + n₀ % k = (k * q + n₀ % k) + k by ring, Function.iterate_add_apply,
        hper, ih]
  rw [← hmod (n₀ / k), Nat.div_add_mod, ← Function.iterate_add_apply, add_comm,
    Function.iterate_add_apply, ← hmn, ← Function.iterate_add_apply]

private noncomputable def orbitColor {X : Type u} (f : X → X) (r x : X) : Fin 3 := by
  classical
  by_cases hinj : Function.Injective fun n : ℕ => f^[n] r
  · exact if hrel : orbitRel f x r then
      ⟨(Classical.choose hrel + Classical.choose (Classical.choose_spec hrel)) % 2, by omega⟩
    else 0
  · let hex_p := exists_orbit_period hinj; let hex_k := Nat.find_spec hex_p
    let k := Nat.find hex_k; let c := f^[Nat.find hex_p] r
    let cycVal : X → ℕ := fun z =>
      if hz : ∃ j < k, f^[j] c = z then if Nat.find hz + 1 = k then 2 else Nat.find hz % 2 else 0
    exact if hrel : orbitRel f x r then
      let d := Nat.find
        (exists_iterate_mem_cycle (Nat.find_spec hex_k).1 (Nat.find_spec hex_k).2 hrel)
      ⟨(cycVal (f^[d] x) + d) % 3, by omega⟩
    else 0

private lemma orbitColor_apply_ne {X : Type u} {f : X → X} (hf : ∀ x : X, f x ≠ x) {r x : X}
    (hrel : orbitRel f x r) : orbitColor f r (f x) ≠ orbitColor f r x := by
  classical
  have hrel' : orbitRel f (f x) r := (orbitSetoid f).trans ⟨0, 1, rfl⟩ hrel
  dsimp only [orbitColor]
  by_cases hinj : Function.Injective fun n : ℕ => f^[n] r
  · simp only [hinj, hrel, hrel', ↓reduceDIte]
    let m₁ := Classical.choose hrel; let n₁ := Classical.choose (Classical.choose_spec hrel)
    let m₂ := Classical.choose hrel'; let n₂ := Classical.choose (Classical.choose_spec hrel')
    have hm₁n₁ : f^[m₁] x = f^[n₁] r := Classical.choose_spec (Classical.choose_spec hrel)
    have hm₂n₂ : f^[m₂] (f x) = f^[n₂] r := Classical.choose_spec (Classical.choose_spec hrel')
    have hsum : n₁ + (m₂ + 1) = n₂ + m₁ := hinj <| by
      calc f^[n₁ + (m₂ + 1)] r = f^[m₁] (f^[m₂ + 1] x) := by
            rw [add_comm, Function.iterate_add_apply, ← hm₁n₁, ← Function.iterate_add_apply,
              add_comm, Function.iterate_add_apply]
        _ = f^[n₂ + m₁] r := by
            rw [Function.iterate_succ_apply, hm₂n₂, ← Function.iterate_add_apply, add_comm]
    intro heq; have hval : (m₂ + n₂) % 2 = (m₁ + n₁) % 2 := congrArg Fin.val heq; omega
  · simp only [hinj, hrel, hrel', ↓reduceDIte]
    let hex_p := exists_orbit_period hinj; let p := Nat.find hex_p
    let hex_k := Nat.find_spec hex_p; let k := Nat.find hex_k; let c := f^[p] r
    have hk_pos : 0 < k := (Nat.find_spec hex_k).1
    have hk_eq : f^[p + k] r = f^[p] r := (Nat.find_spec hex_k).2
    have hc_per : f^[k] c = c := by
      dsimp only [c]; rw [← Function.iterate_add_apply, add_comm]; exact hk_eq
    have hk_two : 2 ≤ k := by
      by_contra hlt; exact hf c (by simpa [show k = 1 by omega] using hc_per)
    have hc_inj : ∀ i < k, ∀ j < k, f^[i] c = f^[j] c → i = j := by
      suffices ∀ i < k, ∀ j < k, i < j → f^[i] c = f^[j] c → False by
        intro i hi j hj hij; rcases lt_trichotomy i j with h | rfl | h
        exacts [False.elim (this i hi j hj h hij), rfl, False.elim (this j hj i hi h hij.symm)]
      intro i _ j _ hij hceq
      refine Nat.find_min hex_k (by omega : k - j + i < k) ⟨by omega, ?_⟩
      calc f^[p + (k - j + i)] r = f^[k - j] (f^[i] c) := by
            dsimp only [c]; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
            congr 1; omega
        _ = f^[p] r := by
            rw [hceq, ← Function.iterate_add_apply, show k - j + j = k by omega, hc_per]
    let K : Set X := {z : X | ∃ j < k, f^[j] c = z}
    let cycVal : X → ℕ := fun z =>
      if hz : ∃ j < k, f^[j] c = z then if Nat.find hz + 1 = k then 2 else Nat.find hz % 2 else 0
    have hK_map : ∀ z ∈ K, f z ∈ K ∧ cycVal (f z) < 3 ∧ cycVal z < 3 ∧
        cycVal (f z) ≠ cycVal z := by
      intro z hz; let j₀ := Nat.find hz; have hj_lt : j₀ < k := (Nat.find_spec hz).1
      have hfz_eq : f z = f^[j₀ + 1] c := by
        rw [← (Nat.find_spec hz).2, Function.iterate_succ_apply' f j₀ c]
      have hcz : cycVal z = if j₀ + 1 = k then 2 else j₀ % 2 := dite_eq_left hz
      by_cases hlast : j₀ + 1 = k
      · have hfz_c : f z = c := by rw [hfz_eq, hlast, hc_per]
        have hfzK : f z ∈ K := ⟨0, hk_pos, hfz_c.symm⟩
        have hcfz : cycVal (f z) = if 0 + 1 = k then 2 else 0 % 2 := by
          rw [show cycVal (f z) = _ from dite_eq_left hfzK,
            hc_inj _ (Nat.find_spec hfzK).1 0 hk_pos ((Nat.find_spec hfzK).2.trans hfz_c)]
        exact ⟨hfzK, by rw [hcfz]; split_ifs <;> omega,
          by rw [hcz, ite_eq_left_iff.mpr fun h => absurd hlast h]; omega,
          by rw [hcfz, hcz]; split_ifs <;> omega⟩
      · have hfzK : f z ∈ K := ⟨j₀ + 1, by omega, hfz_eq.symm⟩
        have hcfz : cycVal (f z) = if (j₀ + 1) + 1 = k then 2 else (j₀ + 1) % 2 := by
          rw [show cycVal (f z) = _ from dite_eq_left hfzK,
            hc_inj _ (Nat.find_spec hfzK).1 _ (by omega) ((Nat.find_spec hfzK).2.trans hfz_eq)]
        exact ⟨hfzK, by rw [hcfz]; split_ifs <;> omega,
          by rw [hcz, ite_eq_right_iff.mpr fun h => absurd h hlast]; omega,
          by rw [hcfz, hcz]; split_ifs <;> omega⟩
    let hex_K := exists_iterate_mem_cycle hk_pos hk_eq hrel
    let hex_K' := exists_iterate_mem_cycle hk_pos hk_eq hrel'
    let d := Nat.find hex_K; let d' := Nat.find hex_K'
    have hdK : f^[d] x ∈ K := Nat.find_spec hex_K
    intro heq
    have hval : (cycVal (f^[d'] (f x)) + d') % 3 = (cycVal (f^[d] x) + d) % 3 :=
      congrArg Fin.val heq
    cases hd : d with
    | zero =>
      have hspec := hK_map x (by simpa [hd] using hdK)
      have hd'0 : d' = 0 := Nat.eq_zero_of_not_pos fun hpos => Nat.find_min hex_K' hpos hspec.1
      rw [hd'0, hd] at hval; simp only [Function.iterate_zero, id_eq, add_zero] at hval
      have := hspec.2.1; have := hspec.2.2.1; have := hspec.2.2.2; omega
    | succ m =>
      have hfmK : f^[m] (f x) ∈ K := by rw [← Function.iterate_succ_apply]; simpa [hd] using hdK
      have hd'_eq : d' = m := le_antisymm (Nat.find_min' hex_K' hfmK) <| by
        by_contra hlt; exact Nat.find_min hex_K (by omega : d' + 1 < d)
          (by rw [Function.iterate_succ_apply]; exact Nat.find_spec hex_K')
      have hiter_eq : f^[d'] (f x) = f^[d] x := by rw [hd'_eq, ← Function.iterate_succ_apply, hd]
      rw [hiter_eq, hd'_eq, hd] at hval; omega

/-- **Katětov's three-coloring theorem**: every fixed-point-free self-map `f : X → X` admits a
partition of `X` into three pairwise disjoint subsets `A₀, A₁, A₂` such that `f '' Aᵢ` is
disjoint from `Aᵢ` for each `i`. -/
theorem katetov_three_coloring {X : Type u} {f : X → X} (hf : ∀ x : X, f x ≠ x) :
    ∃ A₀ A₁ A₂ : Set X,
      Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂ ∧ A₀ ∪ A₁ ∪ A₂ = Set.univ ∧
      Disjoint (f '' A₀) A₀ ∧ Disjoint (f '' A₁) A₁ ∧ Disjoint (f '' A₂) A₂ := by
  let col : X → Fin 3 := fun x => orbitColor f (orbitRep f x) x
  have hcol : ∀ x : X, col (f x) ≠ col x := fun x => by
    dsimp only [col]; rw [orbitRep_apply]; exact orbitColor_apply_ne hf (orbitRel_rep f x)
  have hpre : ∀ i j : Fin 3, i ≠ j → Disjoint (col ⁻¹' {i}) (col ⁻¹' {j}) := fun _ _ hij =>
    Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have himg : ∀ i : Fin 3, Disjoint (f '' (col ⁻¹' {i})) (col ⁻¹' {i}) := fun _ =>
    Set.disjoint_left.mpr fun _ ⟨x, hx, hfx⟩ hy => by subst hfx; exact hcol x (hy.trans hx.symm)
  refine ⟨col ⁻¹' {0}, col ⁻¹' {1}, col ⁻¹' {2}, hpre 0 1 (by decide), hpre 0 2 (by decide),
    hpre 1 2 (by decide), ?_, himg 0, himg 1, himg 2⟩
  ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  have := (col x).isLt
  rcases h : (col x).val with _ | _ | _ | _
  exacts [Or.inl (Or.inl (Fin.ext h)), Or.inl (Or.inr (Fin.ext h)), Or.inr (Fin.ext h), by omega]

/-! ### Multiplier fiber bounds for free Schur ultrafilters -/

private lemma exists_maximal_subsingleton_leftMul {G : Type u} [Mul G] (U A : Set G) :
    ∃ W ⊆ A, (∀ x ∈ U, (W ∩ {y ∈ U | x * y ∈ U}).Subsingleton) ∧
      ∀ y ∈ A \ W, ∃ x ∈ U, y ∈ {y ∈ U | x * y ∈ U} ∧ (W ∩ {y ∈ U | x * y ∈ U}).Nonempty := by
  let L : G → Set G := fun x => {y ∈ U | x * y ∈ U}
  let 𝒮 : Set (Set G) := {W : Set G | W ⊆ A ∧ ∀ x ∈ U, (W ∩ L x).Subsingleton}
  obtain ⟨W, hWmax⟩ := zorn_subset 𝒮 fun c hc𝒮 hchain =>
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun W hWc => (hc𝒮 hWc).1, fun x hxU a ⟨⟨W₁, hW₁c, haW₁⟩, haL⟩
        b ⟨⟨W₂, hW₂c, hbW₂⟩, hbL⟩ =>
      (hchain.total hW₁c hW₂c).elim
        (fun h12 => (hc𝒮 hW₂c).2 x hxU ⟨h12 haW₁, haL⟩ ⟨hbW₂, hbL⟩)
        (fun h21 => (hc𝒮 hW₁c).2 x hxU ⟨haW₁, haL⟩ ⟨h21 hbW₂, hbL⟩)⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
  refine ⟨W, hWmax.prop.1, hWmax.prop.2, fun y ⟨hyA, hyW⟩ => ?_⟩
  by_contra hno; push Not at hno
  have hins : insert y W ∈ 𝒮 := ⟨Set.insert_subset hyA hWmax.prop.1, fun x hxU => by
    rintro a ⟨rfl | haW, haL⟩ b ⟨rfl | hbW, hbL⟩
    · rfl
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp (hno x hxU haL)) b ⟨hbW, hbL⟩)
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp (hno x hxU hbL)) a ⟨haW, haL⟩)
    · exact hWmax.prop.2 x hxU ⟨haW, haL⟩ ⟨hbW, hbL⟩⟩
  exact hyW (hWmax.le_of_ge hins (Set.subset_insert y W) (Set.mem_insert y W))

private noncomputable def maxSubAux {G : Type u} [Mul G] (U : Set G) : ℕ → Set G × Set G
  | 0 => (∅, Classical.choose (exists_maximal_subsingleton_leftMul U (U \ ∅)))
  | m + 1 =>
    let p := maxSubAux U m
    (p.1 ∪ p.2, Classical.choose (exists_maximal_subsingleton_leftMul U (U \ (p.1 ∪ p.2))))

private noncomputable def maxSubSeq {G : Type u} [Mul G] (U : Set G) (m : ℕ) : Set G :=
  (maxSubAux U m).2

private lemma maxSubSeq_spec {G : Type u} [Mul G] (U : Set G) (m : ℕ) :
    maxSubSeq U m ⊆ U \ (⋃ j : Fin m, maxSubSeq U j.1) ∧
      (∀ x ∈ U, (maxSubSeq U m ∩ {y ∈ U | x * y ∈ U}).Subsingleton) ∧
      ∀ y ∈ (U \ ⋃ j : Fin m, maxSubSeq U j.1) \ maxSubSeq U m,
        ∃ x ∈ U, y ∈ {y ∈ U | x * y ∈ U} ∧ (maxSubSeq U m ∩ {y ∈ U | x * y ∈ U}).Nonempty := by
  have hfst : ∀ n : ℕ, (maxSubAux U n).1 = ⋃ j : Fin n, maxSubSeq U j.1 := fun n => by
    induction n with
    | zero => ext x; simp [maxSubAux]
    | succ k ih =>
      ext x; simp only [maxSubAux, Set.mem_union, ih, Set.mem_iUnion, maxSubSeq]
      exact ⟨fun h => h.elim (fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩) (fun hk => ⟨Fin.last k, hk⟩),
        fun ⟨j, hj⟩ => Fin.lastCases Or.inr (fun i hi => Or.inl ⟨i, hi⟩) j hj⟩
  have hspec : maxSubSeq U m ⊆ U \ (maxSubAux U m).1 ∧
      (∀ x ∈ U, (maxSubSeq U m ∩ {y ∈ U | x * y ∈ U}).Subsingleton) ∧
      ∀ y ∈ (U \ (maxSubAux U m).1) \ maxSubSeq U m,
        ∃ x ∈ U, y ∈ {y ∈ U | x * y ∈ U} ∧ (maxSubSeq U m ∩ {y ∈ U | x * y ∈ U}).Nonempty := by
    cases m with
    | zero => exact Classical.choose_spec (exists_maximal_subsingleton_leftMul U (U \ ∅))
    | succ k =>
      exact Classical.choose_spec
        (exists_maximal_subsingleton_leftMul U (U \ ((maxSubAux U k).1 ∪ (maxSubAux U k).2)))
  rwa [hfst m] at hspec

/-- Claim: if `u` is a Schur ultrafilter on `G` and `U ∈ u` has left and right
multiplier fibers in `U` bounded in cardinality by `n : ℕ`, then there exists `W ∈ u` with
`W ⊆ U` such that `W ∩ {y ∈ U | x * y ∈ U}` has cardinality at most `1` for every `x ∈ U`. -/
theorem exists_mem_encard_inter_leftMulSet_le_one {G : Type u} [Group G] {u : Ultrafilter G}
    (hu : IsSchur u) {U : Set G} (hU : U ∈ u) {n : ℕ}
    (hL : ∀ x ∈ U, {y ∈ U | x * y ∈ U}.encard ≤ n)
    (hR : ∀ x ∈ U, {y ∈ U | y * x ∈ U}.encard ≤ n) :
    ∃ W ∈ u, W ⊆ U ∧ ∀ x ∈ U, (W ∩ {y ∈ U | x * y ∈ U}).encard ≤ 1 := by
  classical
  let L : G → Set G := fun x => {y ∈ U | x * y ∈ U}
  let W : ℕ → Set G := maxSubSeq U
  have hW_spec := maxSubSeq_spec U
  have hWdisj : Pairwise fun i j : ℕ => Disjoint (W i) (W j) := by
    have hlt : ∀ i j : ℕ, i < j → Disjoint (W i) (W j) := fun i j hij =>
      Set.disjoint_left.mpr fun z hzi hzj =>
        ((hW_spec j).1 hzj).2 (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hzi⟩)
    intro i j hij; rcases lt_trichotomy i j with h | rfl | h
    exacts [hlt i j h, absurd rfl hij, (hlt j i h).symm]
  let K := (n + 1) ^ 2 + 1
  by_cases hmem : ∃ i ∈ Finset.range K, W i ∈ u
  · obtain ⟨i, _, hWiu⟩ := hmem
    exact ⟨W i, hWiu, ((hW_spec i).1).trans Set.sdiff_subset,
      fun x hxU => Set.encard_le_one_iff_subsingleton.mpr ((hW_spec i).2.1 x hxU)⟩
  · have hnot_un : (⋃ i ∈ (Finset.range K : Set ℕ), W i) ∉ u := fun hun => hmem <|
      let ⟨i, hi, hWiu⟩ :=
        (Ultrafilter.finite_biUnion_mem_iff (Finset.range K).finite_toSet).mp hun
      ⟨i, hi, hWiu⟩
    obtain ⟨x, ⟨hxU, _⟩, y, ⟨hyU, hy_not_un⟩, _⟩ := isSchur_iff.mp hu _
      (Filter.inter_mem hU (u.compl_mem_iff_notMem.mpr hnot_un))
    have hy_rem : ∀ i : Fin K, y ∈ (U \ ⋃ j : Fin i.1, W j.1) \ W i.1 := fun i =>
      ⟨⟨hyU, fun hun => hy_not_un <| let ⟨j, hyj⟩ := Set.mem_iUnion.mp hun
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (j.2.trans i.2))) hyj⟩,
        fun hyi => hy_not_un (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2)) hyi)⟩
    let zFn : Fin K → G := fun i => Classical.choose ((hW_spec i.1).2.2 y (hy_rem i))
    have hzFn_spec : ∀ i : Fin K, zFn i ∈ U ∧ y ∈ L (zFn i) ∧ (W i.1 ∩ L (zFn i)).Nonempty :=
      fun i => Classical.choose_spec ((hW_spec i.1).2.2 y (hy_rem i))
    have hbd : ∀ (S : Finset (Fin K)) (z : G), z ∈ U →
        (∀ i ∈ S, (W i.1 ∩ L z).Nonempty) → S.card ≤ n := fun S z hzU hS => by
      refine Nat.cast_le.mp (?_ : (S.card : ℕ∞) ≤ n)
      let fS : S → G := fun i => Classical.choose (hS i.1 i.2)
      have hfS_W : ∀ i : S, fS i ∈ W i.1.1 := fun i => (Classical.choose_spec (hS i.1 i.2)).1
      have hfS_inj : Function.Injective fS := fun i j hij => by_contra fun hne =>
        Set.disjoint_left.mp (hWdisj fun h => hne (Subtype.ext (Fin.ext h)))
          (hij ▸ hfS_W i) (hfS_W j)
      calc (S.card : ℕ∞) = (fS '' Set.univ).encard := by
            rw [hfS_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
              Fintype.card_coe]
        _ ≤ (L z).encard := Set.encard_le_encard
            (by rintro _ ⟨i, _, rfl⟩; exact (Classical.choose_spec (hS i.1 i.2)).2)
        _ ≤ n := hL z hzU
    let N : Finset (Fin K) := Finset.univ.filter fun i => (W i.1 ∩ L x).Nonempty
    let M : Finset (Fin K) := Finset.univ.filter fun i => ¬ (W i.1 ∩ L x).Nonempty
    have hN_le : N.card ≤ n := hbd N x hxU fun _ hi => (Finset.mem_filter.mp hi).2
    have hNM : N.card + M.card = K := by
      simpa [N, M] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K))) (fun i : Fin K => (W i.1 ∩ L x).Nonempty)
    have hR_fin : {z ∈ U | z * y ∈ U}.Finite := Set.finite_of_encard_le_coe (hR y hyU)
    have hR_card : hR_fin.toFinset.card ≤ n := Nat.cast_le.mp <| by
      rw [← hR_fin.encard_eq_coe_toFinset_card]; exact hR y hyU
    have hz_maps : ∀ i ∈ M, zFn i ∈ hR_fin.toFinset := fun i _ =>
      hR_fin.mem_toFinset.mpr ⟨(hzFn_spec i).1, (hzFn_spec i).2.1.2⟩
    have hK_expand : K = n * n + 2 * n + 2 := by dsimp only [K]; ring
    have hcard_lt : hR_fin.toFinset.card * n < M.card := by
      have := Nat.mul_le_mul_right n hR_card; omega
    obtain ⟨z₀, hz₀R, hfiber_gt⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hz_maps hcard_lt
    exact absurd (hbd _ z₀ (hR_fin.mem_toFinset.mp hz₀R).1 fun i hi => by
      have h := (hzFn_spec i).2.2; rwa [(Finset.mem_filter.mp hi).2] at h) (not_le_of_gt hfiber_gt)

private lemma exists_mem_of_katetov_on_set {G : Type u} {u : Ultrafilter G} {W : Set G}
    (hWu : W ∈ u) {f : G → G} (hfW : ∀ x ∈ W, f x ∈ W ∧ f x ≠ x) :
    ∃ A ⊆ W, A ∈ u ∧ Disjoint (f '' A) A := by
  let g : W → W := fun x => ⟨f x.1, (hfW x.1 x.2).1⟩
  obtain ⟨A₀, A₁, A₂, _, _, _, huniv, hdisj₀, hdisj₁, hdisj₂⟩ :=
    katetov_three_coloring (f := g) fun x h => (hfW x.1 x.2).2 (congrArg Subtype.val h)
  have hun_mem : Subtype.val '' A₀ ∪ Subtype.val '' A₁ ∪ Subtype.val '' A₂ ∈ u :=
    Filter.mem_of_superset hWu fun x hx => by
      have hmem : (⟨x, hx⟩ : W) ∈ A₀ ∪ A₁ ∪ A₂ := by rw [huniv]; trivial
      rcases hmem with (h0 | h1) | h2
      exacts [Or.inl (Or.inl ⟨⟨x, hx⟩, h0, rfl⟩), Or.inl (Or.inr ⟨⟨x, hx⟩, h1, rfl⟩),
        Or.inr ⟨⟨x, hx⟩, h2, rfl⟩]
  have hlift : ∀ B : Set W, Disjoint (g '' B) B →
      Subtype.val '' B ⊆ W ∧ Disjoint (f '' (Subtype.val '' B)) (Subtype.val '' B) := by
    intro B hd; refine ⟨by rintro _ ⟨x, _, rfl⟩; exact x.2, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨_, ⟨x, hxB, rfl⟩, rfl⟩ ⟨y, hyB, hyx⟩
    exact Set.disjoint_left.mp hd ⟨x, hxB, Subtype.ext hyx.symm⟩ hyB
  rcases Ultrafilter.union_mem_iff.mp hun_mem with h01 | h2
  · rcases Ultrafilter.union_mem_iff.mp h01 with h0 | h1
    exacts [⟨_, (hlift A₀ hdisj₀).1, h0, (hlift A₀ hdisj₀).2⟩,
      ⟨_, (hlift A₁ hdisj₁).1, h1, (hlift A₁ hdisj₁).2⟩]
  · exact ⟨_, (hlift A₂ hdisj₂).1, h2, (hlift A₂ hdisj₂).2⟩

/-- Proposition: if `u` is a free Schur ultrafilter on a group `G`, then for
every `U ∈ u` and `n : ℕ` there exists `x ∈ U` such that either `{y ∈ U | x * y ∈ U}` or
`{y ∈ U | y * x ∈ U}` has extended cardinality strictly greater than `n`. -/
theorem exists_mem_encard_mul_gt_of_isFree_of_isSchur {G : Type u} [Group G] {u : Ultrafilter G}
    (hfree : u.IsFree) (hu : IsSchur u) {U : Set G} (hU : U ∈ u) (n : ℕ) :
    ∃ x ∈ U, (n : ℕ∞) < {y ∈ U | x * y ∈ U}.encard ∨
      (n : ℕ∞) < {y ∈ U | y * x ∈ U}.encard := by
  classical
  by_contra hcontra; push Not at hcontra
  obtain ⟨W, hWu, hWU, hWle⟩ := exists_mem_encard_inter_leftMulSet_le_one hu hU
    (fun x hx => (hcontra x hx).1) (fun x hx => (hcontra x hx).2)
  let W' : Set G := {x ∈ W | ∃ y ∈ W, x * y ∈ W}
  have hW'u : W' ∈ u := isSchur_iff_left_mul_set_mem.mp hu W hWu
  let yFn : G → G := fun x => if hx : ∃ y ∈ W, x * y ∈ W then Classical.choose hx else 1
  have hyFn_spec : ∀ x ∈ W', yFn x ∈ W ∧ x * yFn x ∈ W := fun x hx => by
    have heq : yFn x = Classical.choose hx.2 := dite_eq_left hx.2
    rw [heq]; exact Classical.choose_spec hx.2
  have hyFn_uniq : ∀ x ∈ W', ∀ y ∈ W, x * y ∈ U → y = yFn x := fun x hxW' y hyW hxyU =>
    (Set.encard_le_one_iff_subsingleton.mp (hWle x (hWU hxW'.1)))
      ⟨hyW, hWU hyW, hxyU⟩ ⟨(hyFn_spec x hxW').1, hWU (hyFn_spec x hxW').1,
        hWU (hyFn_spec x hxW').2⟩
  let T : Set G := {x ∈ W' | yFn x ≠ x}
  let S : Set G := {x ∈ W' | yFn x = x}
  have hW'_sub : W' ⊆ T ∪ S := fun x hx =>
    if h : yFn x = x then Or.inr ⟨hx, h⟩ else Or.inl ⟨hx, h⟩
  rcases Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hW'u hW'_sub) with hTu | hSu
  · obtain ⟨z, hzT⟩ := Filter.nonempty_of_mem hTu
    let f : G → G := fun x => if x ∈ T then yFn x else z
    obtain ⟨A, hAW, hAu, hdisj⟩ := exists_mem_of_katetov_on_set hWu (f := f) fun x _ => by
      dsimp only [f]; split_ifs with hxT
      exacts [⟨(hyFn_spec x hxT.1).1, hxT.2⟩, ⟨hzT.1.1, fun hzx => hxT (hzx ▸ hzT)⟩]
    let A' : Set G := A ∩ T
    have hA'u : A' ∈ u := Filter.inter_mem hAu hTu
    have hfA'u : f '' A' ∈ u := Filter.mem_of_superset
      (isSchur_iff_right_mul_set_mem.mp hu A' hA'u) fun y ⟨hyA', x, hxA', hxyA'⟩ =>
        ⟨x, hxA', by dsimp only [f]; rw [ite_eq_left_iff.mpr fun h => absurd hxA'.2 h,
          hyFn_uniq x hxA'.2.1 y (hAW hyA'.1) (hWU (hAW hxyA'.1))]⟩
    obtain ⟨_, ⟨x, hxA', rfl⟩, hwA'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hfA'u hA'u)
    exact Set.disjoint_left.mp hdisj ⟨x, hxA'.1, rfl⟩ hwA'.1
  · let S' : Set G := S ∩ {(1 : G)}ᶜ
    have hS'u : S' ∈ u := Filter.inter_mem hSu
      ((Ultrafilter.isFree_iff_compl_mem_of_finite u).mp hfree {1} (Set.finite_singleton 1))
    obtain ⟨s, hsS'⟩ := Filter.nonempty_of_mem hS'u
    let g : G → G := fun x => if x ∈ S' then x * x else s
    obtain ⟨A, hAW, hAu, hdisj⟩ := exists_mem_of_katetov_on_set hWu (f := g) fun x _ => by
      dsimp only [g]; split_ifs with hxS'
      · exact ⟨by have h := (hyFn_spec x hxS'.1.1).2; rwa [hxS'.1.2] at h,
          fun hxx => hxS'.2 (Set.mem_singleton_iff.mpr (by simpa using congrArg (x⁻¹ * ·) hxx))⟩
      · exact ⟨hsS'.1.1.1, fun hsx => hxS' (hsx ▸ hsS')⟩
    let A' : Set G := A ∩ S'
    have hA'u : A' ∈ u := Filter.inter_mem hAu hS'u
    have hgA'u : g '' A' ∈ u := Filter.mem_of_superset
      (Filter.inter_mem (isSchur_iff_mul_mem.mp hu A' hA'u A' hA'u) hWu) fun
        | _, ⟨⟨x, hxA', y, hyA', rfl⟩, hxyW⟩ => by
          cases (hyFn_uniq x hxA'.2.1.1 y (hAW hyA'.1) (hWU hxyW)).trans hxA'.2.1.2
          exact ⟨x, hxA', by dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd hxA'.2 h]⟩
    obtain ⟨_, ⟨x, hxA', rfl⟩, hwA'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hgA'u hA'u)
    exact Set.disjoint_left.mp hdisj ⟨x, hxA'.1, rfl⟩ hwA'.1

/-- Corollary (`\label{nice}`, repaired with `u.IsFree`): if `u` is a free Schur ultrafilter on a
commutative group `G`, then for every `U ∈ u` and `n : ℕ` there exists `x ∈ U` such that
`{y ∈ U | x * y ∈ U}` has extended cardinality strictly greater than `n`. -/
theorem exists_mem_encard_mul_gt_of_commGroup {G : Type u} [CommGroup G] {u : Ultrafilter G}
    (hfree : u.IsFree) (hu : IsSchur u) {U : Set G} (hU : U ∈ u) (n : ℕ) :
    ∃ x ∈ U, (n : ℕ∞) < {y ∈ U | x * y ∈ U}.encard := by
  obtain ⟨x, hxU, hL | hR⟩ := exists_mem_encard_mul_gt_of_isFree_of_isSchur hfree hu hU n
  · exact ⟨x, hxU, hL⟩
  · exact ⟨x, hxU, (show {y ∈ U | x * y ∈ U} = {y ∈ U | y * x ∈ U} by ext; simp [mul_comm]) ▸ hR⟩

/-- Discrepancy counterexample for the literal unguarded statement of Corollary:
on the infinite discrete commutative group `Multiplicative ℤ`, the principal ultrafilter `pure 1`
is Schur, yet `{1} ∈ pure 1` satisfies `{y ∈ {1} | x * y ∈ {1}}.encard = 1 ≤ 1` for all `x`. -/
theorem not_forall_isSchur_exists_mem_encard_mul_gt_multiplicative_int :
    ∃ (u : Ultrafilter (Multiplicative ℤ)) (U : Set (Multiplicative ℤ)) (n : ℕ),
      IsSchur u ∧ U ∈ u ∧ ¬ ∃ x ∈ U, (n : ℕ∞) < {y ∈ U | x * y ∈ U}.encard := by
  refine ⟨1, {1}, 1, isSchur_one, Ultrafilter.mem_pure.mpr rfl, fun ⟨x, _, hgt⟩ => ?_⟩
  have hsub : {y ∈ ({1} : Set (Multiplicative ℤ)) | x * y ∈ ({1} : Set (Multiplicative ℤ))} ⊆
      ({1} : Set (Multiplicative ℤ)) := fun _ hy => hy.1
  have hle : {y ∈ ({1} : Set (Multiplicative ℤ)) | x * y ∈ ({1} : Set (Multiplicative ℤ))}.encard ≤
      ((1 : ℕ) : ℕ∞) := (Set.encard_le_encard hsub).trans (by simp)
  exact not_lt_of_ge hle hgt

/-! ### Countable P-points, selective ultrafilters, and Schur antipodes -/

/-- A sequence `C : ℕ → Set X` is a *countable partition* of `X` if its members are pairwise
disjoint and cover `Set.univ` (allowing empty pieces). -/
def IsCountablePartition {X : Type u} (C : ℕ → Set X) : Prop :=
  Pairwise (fun m n : ℕ => Disjoint (C m) (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ

theorem isCountablePartition_def {X : Type u} (C : ℕ → Set X) :
    IsCountablePartition C =
      ((Pairwise fun m n : ℕ => Disjoint (C m) (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ) := by rfl

@[simp, grind =]
theorem isCountablePartition_iff {X : Type u} {C : ℕ → Set X} :
    IsCountablePartition C ↔
      (Pairwise fun m n : ℕ => Disjoint (C m) (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ := Iff.rfl

/-- An ultrafilter `u` on `X` is a *countable P-point* if `u` is free and for every countable
partition `C : ℕ → Set X` with `C n ∉ u` for all `n : ℕ`, there exists `U ∈ u` such that `U ∩ C n`
is finite for all `n : ℕ`. -/
def IsCountablePPoint {X : Type u} (u : Ultrafilter X) : Prop :=
  u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
    ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Finite

theorem isCountablePPoint_def {X : Type u} (u : Ultrafilter X) :
    IsCountablePPoint u =
      (u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
        ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Finite) := by rfl

@[simp, grind =]
theorem isCountablePPoint_iff {X : Type u} {u : Ultrafilter X} :
    IsCountablePPoint u ↔
      u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
        ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Finite := Iff.rfl

theorem IsCountablePPoint.isFree {X : Type u} {u : Ultrafilter X} (hu : IsCountablePPoint u) :
    u.IsFree := hu.1

/-- An ultrafilter `u` on `X` is *countable selective* if `u` is free and for every countable
partition `C : ℕ → Set X` with `C n ∉ u` for all `n : ℕ`, there exists `U ∈ u` such that `U ∩ C n`
has at most one element for all `n : ℕ`. -/
def IsCountableSelective {X : Type u} (u : Ultrafilter X) : Prop :=
  u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
    ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton

theorem isCountableSelective_def {X : Type u} (u : Ultrafilter X) :
    IsCountableSelective u =
      (u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
        ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton) := by rfl

@[simp, grind =]
theorem isCountableSelective_iff {X : Type u} {u : Ultrafilter X} :
    IsCountableSelective u ↔
      u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
        ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton := Iff.rfl

theorem IsCountableSelective.isFree {X : Type u} {u : Ultrafilter X}
    (hu : IsCountableSelective u) : u.IsFree := hu.1

/-- Equivalent `Set.encard ≤ 1` formulation of `IsCountableSelective`. -/
theorem isCountableSelective_iff_encard_le_one {X : Type u} {u : Ultrafilter X} :
    IsCountableSelective u ↔
      u.IsFree ∧ ∀ C : ℕ → Set X, IsCountablePartition C → (∀ n : ℕ, C n ∉ u) →
        ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).encard ≤ 1 := by
  simp only [isCountableSelective_iff, Set.encard_le_one_iff_subsingleton]

/-- Every countable selective ultrafilter is a countable P-point. -/
theorem IsCountableSelective.isCountablePPoint {X : Type u} {u : Ultrafilter X}
    (hu : IsCountableSelective u) : IsCountablePPoint u :=
  ⟨hu.1, fun C hC hnot =>
    let ⟨U, hUu, hsub⟩ := hu.2 C hC hnot; ⟨U, hUu, fun n => (hsub n).finite⟩⟩

private lemma isCountablePartition_disjointify {X : Type u} (D : ℕ → Set X) :
    IsCountablePartition fun n : ℕ =>
      match n with
      | 0 => (⋃ k : ℕ, D k)ᶜ
      | m + 1 => D m \ ⋃ i ∈ Finset.range m, D i := by
  classical
  have hlt_disj : ∀ i j : ℕ, i < j →
      Disjoint
        (match i with | 0 => (⋃ k : ℕ, D k)ᶜ | m + 1 => D m \ ⋃ l ∈ Finset.range m, D l)
        (match j with | 0 => (⋃ k : ℕ, D k)ᶜ | m + 1 => D m \ ⋃ l ∈ Finset.range m, D l) := by
    intro i j hlt; cases i <;> cases j
    · omega
    · exact Set.disjoint_left.mpr fun _ hx0 hxm => hx0 (Set.mem_iUnion.mpr ⟨_, hxm.1⟩)
    · omega
    · exact Set.disjoint_left.mpr fun _ hxa hxb =>
        hxb.2 (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hxa.1)
  refine ⟨fun i j hij => ?_, ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · exact hlt_disj i j h
    · exact absurd rfl hij
    · exact (hlt_disj j i h).symm
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ m : ℕ, x ∈ D m
    · refine ⟨Nat.find hex + 1, Nat.find_spec hex, fun hun => ?_⟩
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨him, rfl⟩, hxi⟩ := hun
      exact Nat.find_min hex (Finset.mem_range.mp him) hxi
    · exact ⟨0, by simpa [Set.mem_iUnion] using hex⟩

/-- A free ultrafilter `u` is a countable P-point if and only if `(u : Filter X)` has countable
pseudointersections (`Filter.HasCountablePseudointersections`). -/
theorem isCountablePPoint_iff_isFree_and_hasCountablePseudointersections
    {X : Type u} {u : Ultrafilter X} :
    IsCountablePPoint u ↔ u.IsFree ∧ (u : Filter X).HasCountablePseudointersections := by
  classical
  rw [isCountablePPoint_iff, Filter.hasCountablePseudointersections_iff]
  refine and_congr_right fun _ => ⟨fun hp S hSu => ?_, fun hps C _ hnot => ?_⟩
  · by_cases hinter : (⋂ k : ℕ, S k) ∈ u
    · exact ⟨⋂ k : ℕ, S k, hinter, fun n => Set.finite_empty.subset fun _ ⟨hx, hnot⟩ =>
        hnot (Set.mem_iInter.mp hx n)⟩
    · let D : ℕ → Set X := fun m => (S m)ᶜ
      let C : ℕ → Set X := fun n =>
        match n with | 0 => (⋃ k : ℕ, D k)ᶜ | m + 1 => D m \ ⋃ i ∈ Finset.range m, D i
      have hC_not : ∀ n : ℕ, C n ∉ u := by
        intro n; cases n with
        | zero =>
          have heq : C 0 = ⋂ k : ℕ, S k := by ext x; simp [C, D]
          rwa [heq]
        | succ m =>
          exact fun hm => u.compl_mem_iff_notMem.mp
            (Filter.mem_of_superset hm Set.sdiff_subset) (hSu m)
      obtain ⟨U, hUu, hUfin⟩ := hp C (isCountablePartition_disjointify D) hC_not
      refine ⟨U, hUu, fun n =>
        ((Finset.range (n + 1)).finite_toSet.biUnion fun i _ => hUfin (i + 1)).subset ?_⟩
      rintro x ⟨hxU, hxSn⟩
      have hex : ∃ m : ℕ, x ∈ D m := ⟨n, hxSn⟩
      refine Set.mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hxSn)))
        ⟨hxU, Nat.find_spec hex, fun hun => ?_⟩
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨him, rfl⟩, hxi⟩ := hun
      exact Nat.find_min hex (Finset.mem_range.mp him) hxi
  · obtain ⟨B, hBu, hBfin⟩ := hps (fun n => (C n)ᶜ) fun n => u.compl_mem_iff_notMem.mpr (hnot n)
    exact ⟨B, hBu, fun n => (hBfin n).subset fun _ ⟨hxB, hxCn⟩ => ⟨hxB, fun h => h hxCn⟩⟩

/-- Every countable P-point ultrafilter is a weak P-point (`Ultrafilter.IsWeakPPoint`). -/
theorem IsCountablePPoint.isWeakPPoint {X : Type u} {u : Ultrafilter X}
    (hu : IsCountablePPoint u) : u.IsWeakPPoint :=
  let ⟨hfree, hps⟩ := isCountablePPoint_iff_isFree_and_hasCountablePseudointersections.mp hu
  hfree.isWeakPPoint_of_hasCountablePseudointersections hps

private lemma isCountablePartition_preimage_equiv {X : Type u} {Y : Type v} (e : X ≃ Y)
    {C : ℕ → Set Y} (hC : IsCountablePartition C) :
    IsCountablePartition (fun n => e ⁻¹' C n) := by
  refine ⟨fun i j hij => Set.disjoint_left.mpr fun _ hxi hxj =>
    Set.disjoint_left.mp (hC.1 hij) hxi hxj, ?_⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  have hmem : e x ∈ (Set.univ : Set Y) := trivial
  rwa [← hC.2, Set.mem_iUnion] at hmem

private lemma isFree_map_equiv_iff {X : Type u} {Y : Type v} (e : X ≃ Y) {u : Ultrafilter X} :
    (u.map e).IsFree ↔ u.IsFree := by
  simp only [Ultrafilter.isFree_iff_notMem_of_finite]
  exact ⟨fun h s hs hsu => h (e '' s) (hs.image e)
      (Ultrafilter.mem_map.mpr (Filter.mem_of_superset hsu (Set.subset_preimage_image e s))),
    fun h t ht htu => h (e ⁻¹' t) (ht.preimage e.injective.injOn) htu⟩

private lemma isCountablePPoint_map_equiv {X : Type u} {Y : Type v} (e : X ≃ Y)
    {u : Ultrafilter X} (h : IsCountablePPoint u) : IsCountablePPoint (u.map e) := by
  rcases h with ⟨hfree, hp⟩
  refine ⟨(isFree_map_equiv_iff e).mpr hfree, fun C hC hnot => ?_⟩
  obtain ⟨U, hUu, hUfin⟩ := hp (fun n => e ⁻¹' C n)
    (isCountablePartition_preimage_equiv e hC) fun n hn => hnot n (Ultrafilter.mem_map.mpr hn)
  refine ⟨e '' U,
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hUu (Set.subset_preimage_image e U)),
    fun n => ((hUfin n).image e).subset ?_⟩
  rintro _ ⟨⟨x, hxU, rfl⟩, hexC⟩; exact ⟨x, ⟨hxU, hexC⟩, rfl⟩

/-- Equivalence of `IsCountablePPoint` along a bijection `e : X ≃ Y`. -/
theorem isCountablePPoint_map_equiv_iff {X : Type u} {Y : Type v} (e : X ≃ Y)
    {u : Ultrafilter X} : IsCountablePPoint (u.map e) ↔ IsCountablePPoint u := by
  refine ⟨fun h => ?_, isCountablePPoint_map_equiv e⟩
  have h' := isCountablePPoint_map_equiv e.symm h
  have hmap : (u.map e).map e.symm = u := by ext s; simp
  rwa [hmap] at h'

private lemma isCountableSelective_map_equiv {X : Type u} {Y : Type v} (e : X ≃ Y)
    {u : Ultrafilter X} (h : IsCountableSelective u) : IsCountableSelective (u.map e) := by
  rcases h with ⟨hfree, hs⟩
  refine ⟨(isFree_map_equiv_iff e).mpr hfree, fun C hC hnot => ?_⟩
  obtain ⟨U, hUu, hUsub⟩ := hs (fun n => e ⁻¹' C n)
    (isCountablePartition_preimage_equiv e hC) fun n hn => hnot n (Ultrafilter.mem_map.mpr hn)
  refine ⟨e '' U,
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hUu (Set.subset_preimage_image e U)),
    fun n => ?_⟩
  rintro _ ⟨⟨x, hxU, rfl⟩, hexC⟩ _ ⟨⟨y, hyU, rfl⟩, heyC⟩
  exact congrArg e (hUsub n ⟨hxU, hexC⟩ ⟨hyU, heyC⟩)

/-- Equivalence of `IsCountableSelective` along a bijection `e : X ≃ Y`. -/
theorem isCountableSelective_map_equiv_iff {X : Type u} {Y : Type v} (e : X ≃ Y)
    {u : Ultrafilter X} : IsCountableSelective (u.map e) ↔ IsCountableSelective u := by
  refine ⟨fun h => ?_, isCountableSelective_map_equiv e⟩
  have h' := isCountableSelective_map_equiv e.symm h
  have hmap : (u.map e).map e.symm = u := by ext s; simp
  rwa [hmap] at h'

/-- On `ℕ`, `IsCountablePPoint` agrees with the canonical `Ultrafilter.IsPPoint` predicate. -/
theorem isCountablePPoint_nat_iff {u : Ultrafilter ℕ} :
    IsCountablePPoint u ↔ u.IsPPoint := by
  rw [isCountablePPoint_iff_isFree_and_hasCountablePseudointersections,
    Ultrafilter.isPPoint_iff_isFree_and_hasCountablePseudointersections]

/-- On `ℕ`, `IsCountableSelective` agrees with the canonical `Ultrafilter.IsSelective`
predicate. -/
theorem isCountableSelective_nat_iff {u : Ultrafilter ℕ} :
    IsCountableSelective u ↔ u.IsSelective := by
  classical
  refine ⟨fun hsel => ?_, fun hsel => ?_⟩
  · rw [Ultrafilter.isSelective_iff_isFree_and_forall]
    refine ⟨hsel.1, fun g => ?_⟩
    by_cases hmem : ∃ n : ℕ, g ⁻¹' {n} ∈ u
    · obtain ⟨n, hn⟩ := hmem
      exact Or.inl (Filter.isBoundedMod_iff.mpr
        ⟨n, Filter.mem_of_superset hn fun _ hx => le_of_eq hx⟩)
    · push Not at hmem
      have hpart : IsCountablePartition (fun n : ℕ => g ⁻¹' {n}) :=
        ⟨fun m n hmn => Set.disjoint_left.mpr fun _ hxm hxn => hmn (hxm.symm.trans hxn),
          by ext x; simp⟩
      obtain ⟨U, hUu, hUsub⟩ := hsel.2 (fun n => g ⁻¹' {n}) hpart hmem
      exact Or.inr (Filter.isInjMod_iff.mpr
        ⟨U, hUu, fun _ hx _ hy hxy => hUsub (g _) ⟨hx, hxy⟩ ⟨hy, rfl⟩⟩)
  · rw [Ultrafilter.isSelective_iff_isFree_and_forall] at hsel
    refine ⟨hsel.1, fun C hC hnot => ?_⟩
    have hex_cov : ∀ x : ℕ, ∃ n : ℕ, x ∈ C n := fun x => by
      have h : x ∈ (Set.univ : Set ℕ) := trivial; rwa [← hC.2, Set.mem_iUnion] at h
    let g : ℕ → ℕ := fun x => Nat.find (hex_cov x)
    have hg_eq : ∀ x n, x ∈ C n ↔ g x = n := fun x n =>
      ⟨fun hxn => by_contra fun hne =>
          Set.disjoint_left.mp (hC.1 hne) (Nat.find_spec (hex_cov x)) hxn,
        fun hgn => hgn ▸ Nat.find_spec (hex_cov x)⟩
    rcases hsel.2 g with hbd | hinj
    · obtain ⟨c, hc⟩ := Filter.isBoundedMod_iff.mp hbd
      have hsub : {x : ℕ | g x ≤ c} ⊆ ⋃ n ∈ (Finset.range (c + 1) : Set ℕ), C n := fun x hx =>
        Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)))
          ((hg_eq x (g x)).mpr rfl)
      obtain ⟨n, _, hCn⟩ := (Ultrafilter.finite_biUnion_mem_iff
        (Finset.range (c + 1)).finite_toSet).mp (Filter.mem_of_superset hc hsub)
      exact False.elim (hnot n hCn)
    · obtain ⟨U, hUu, hUinj⟩ := Filter.isInjMod_iff.mp hinj
      exact ⟨U, hUu, fun n x hx y hy => hUinj hx.1 hy.1
        (((hg_eq x n).mp hx.2).trans ((hg_eq y n).mp hy.2).symm)⟩

/-- Left multiplication on `Ultrafilter G` by `pure g` with `g ≠ 1` has no fixed points. -/
theorem pure_mul_ne_self_of_ne_one {G : Type u} [Group G] {g : G} (hg : g ≠ 1)
    (u : Ultrafilter G) : (pure g : Ultrafilter G) * u ≠ u := by
  intro heq
  obtain ⟨A₀, A₁, A₂, _, _, _, huniv, hdisj₀, hdisj₁, hdisj₂⟩ :=
    katetov_three_coloring (f := fun x : G => g * x) fun x hx =>
      hg (by simpa using congrArg (· * x⁻¹) hx)
  have hun : A₀ ∪ A₁ ∪ A₂ ∈ u := by rw [huniv]; exact Filter.univ_mem
  have hcontra : ∀ A : Set G, A ∈ u → Disjoint ((g * ·) '' A) A → False := fun A hAu hdisj => by
    have hgAu : (g * ·) '' A ∈ (pure g : Ultrafilter G) * u := by
      rw [mem_ultrafilter_mul_iff, Ultrafilter.mem_pure]
      exact Filter.mem_of_superset hAu fun x hx => ⟨x, hx, rfl⟩
    rw [heq] at hgAu
    obtain ⟨_, hw₁, hw₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hgAu hAu)
    exact Set.disjoint_left.mp hdisj hw₁ hw₂
  rcases Ultrafilter.union_mem_iff.mp hun with h01 | h2
  · rcases Ultrafilter.union_mem_iff.mp h01 with h0 | h1
    · exact hcontra A₀ h0 hdisj₀
    · exact hcontra A₁ h1 hdisj₁
  · exact hcontra A₂ h2 hdisj₂

private lemma pure_mul_injective {G : Type u} [Group G] (w : Ultrafilter G) :
    Function.Injective fun g : G => (pure g : Ultrafilter G) * w := by
  intro g₁ g₂ heq; dsimp only at heq; by_contra hne
  have hg : g₁ * g₂⁻¹ ≠ 1 := fun h => hne (eq_of_mul_inv_eq_one h)
  have hmul : (pure (g₁ * g₂⁻¹) : Ultrafilter G) * ((pure g₂ : Ultrafilter G) * w) =
      (pure g₁ : Ultrafilter G) * w := by
    rw [← mul_assoc, ← pureMonoidHom_apply, ← pureMonoidHom_apply, ← map_mul, inv_mul_cancel_right,
      pureMonoidHom_apply]
  exact pure_mul_ne_self_of_ne_one hg (pure g₂ * w) (hmul.trans heq)

/-- On a countable group `G`, no product `v * w` of two free ultrafilters `v, w` on `G` is a weak
P-point (`Ultrafilter.IsWeakPPoint`). -/
theorem not_isWeakPPoint_mul_of_isFree {G : Type u} [Group G] [Countable G]
    {v w : Ultrafilter G} (hv : v.IsFree) (hw : w.IsFree) :
    ¬ (v * w).IsWeakPPoint := by
  classical
  intro hwp
  let p : {z : Ultrafilter G // z.IsFree} := ⟨v * w, isFree_mul_of_right v hw⟩
  let fOrb : G → {z : Ultrafilter G // z.IsFree} := fun g =>
    ⟨(pure g : Ultrafilter G) * w, isFree_mul_of_right (pure g) hw⟩
  let C : Set {z : Ultrafilter G // z.IsFree} := Set.range fOrb \ {p}
  have hp_cl : p ∈ closure C := by
    rw [mem_closure_iff]; intro O hO hpO
    obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨_, ⟨A, rfl⟩, hpA, hAU⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hUopen.mem_nhds hpO)
    have hAinf : {g : G | {y : G | g * y ∈ A} ∈ w}.Infinite := fun hfin =>
      (Ultrafilter.isFree_iff_notMem_of_finite v).mp hv _ hfin (mem_ultrafilter_mul_iff.mp hpA)
    have hbad : {g : G | (pure g : Ultrafilter G) * w = v * w}.Subsingleton :=
      fun _ hg₁ _ hg₂ => pure_mul_injective w (hg₁.trans hg₂.symm)
    obtain ⟨g, hgA, hg_ne⟩ := (hAinf.sdiff hbad.finite).nonempty
    have hqA : A ∈ (fOrb g).1 := by
      change A ∈ (pure g : Ultrafilter G) * w
      rwa [mem_ultrafilter_mul_iff, Ultrafilter.mem_pure]
    exact ⟨fOrb g, hAU hqA, ⟨g, rfl⟩, fun hqp => hg_ne (congrArg Subtype.val hqp)⟩
  exact (Ultrafilter.isWeakPPoint_iff_not_mem_closure_remainder p).mp
    hwp C ((Set.countable_range fOrb).mono Set.sdiff_subset) (fun h => h.2 rfl) hp_cl

/-- On a countable group `G`, no product `v * w` of two free ultrafilters `v, w` on `G` is a
countable P-point. -/
theorem not_isCountablePPoint_mul_of_isFree {G : Type u} [Group G] [Countable G]
    {v w : Ultrafilter G} (hv : v.IsFree) (hw : w.IsFree) :
    ¬ IsCountablePPoint (v * w) :=
  fun hp => not_isWeakPPoint_mul_of_isFree hv hw hp.isWeakPPoint

/-- No free idempotent ultrafilter on a countable group `G` is a weak P-point. -/
theorem not_isWeakPPoint_of_isFree_of_isIdempotentElem {G : Type u} [Group G] [Countable G]
    {u : Ultrafilter G} (hfree : u.IsFree) (hidem : IsIdempotentElem u) :
    ¬ u.IsWeakPPoint := by
  have heq : u * u = u := hidem; rw [← heq]; exact not_isWeakPPoint_mul_of_isFree hfree hfree

/-- Proposition: on a countable group `G`, no infinitary Schur ultrafilter
is a countable P-point. -/
theorem not_isCountablePPoint_of_isInfinitarySchur {G : Type u} [Group G] [Countable G]
    {u : Ultrafilter G} (hu : IsInfinitarySchur u) :
    ¬ IsCountablePPoint u := by
  classical
  intro hp
  have hnot_idem : ¬ IsIdempotentElem u :=
    fun hidem => not_isWeakPPoint_of_isFree_of_isIdempotentElem hu.isFree hidem hp.isWeakPPoint
  have hexU : ∃ U ∈ u, ∀ x ∈ U, {y ∈ U | x * y ∈ U} ∉ u := by
    by_contra hall; push Not at hall
    refine hnot_idem (isIdempotentElem_ultrafilter_iff.mpr fun U hU => ?_)
    obtain ⟨x, hxU, hLx⟩ := hall U hU
    exact ⟨x, hxU, {y ∈ U | x * y ∈ U}, hLx, by rintro _ ⟨y, hy, rfl⟩; exact hy.2⟩
  obtain ⟨U, hUu, hL_not⟩ := hexU
  let L : G → Set G := fun x => {y ∈ U | x * y ∈ U}
  have hYU : {y ∈ U | ∃ x ∈ U, x * y ∈ U} ∈ u :=
    isSchur_iff_right_mul_set_mem.mp hu.isSchur U hUu
  let _ : Nonempty G := ⟨(Filter.nonempty_of_mem hUu).some⟩
  obtain ⟨enumG, henumG⟩ := exists_surjective_nat G
  let D : ℕ → Set G := fun n => if enumG n ∈ U then L (enumG n) else ∅
  let C : ℕ → Set G := fun n =>
    match n with | 0 => (⋃ k : ℕ, D k)ᶜ | m + 1 => D m \ ⋃ i ∈ Finset.range m, D i
  have hun_eq : (⋃ k : ℕ, D k) = {y ∈ U | ∃ x ∈ U, x * y ∈ U} := by
    ext y; simp only [Set.mem_iUnion, D, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hyn⟩ => ?_, fun ⟨hyU, x, hxU, hxyU⟩ => ?_⟩
    · split_ifs at hyn with hxn; exacts [⟨hyn.1, enumG n, hxn, hyn.2⟩, False.elim hyn]
    · obtain ⟨n, rfl⟩ := henumG x; exact ⟨n, by simp [hxU, L, hyU, hxyU]⟩
  have hC_not : ∀ n : ℕ, C n ∉ u := fun n => by
    cases n with
    | zero => dsimp only [C]; rw [hun_eq]; exact fun hc => u.compl_mem_iff_notMem.mp hc hYU
    | succ m =>
      intro hm; have hDm : D m ∈ u := Filter.mem_of_superset hm Set.sdiff_subset
      dsimp only [D] at hDm; split_ifs at hDm with hxm
      exacts [hL_not (enumG m) hxm hDm, u.empty_notMem hDm]
  obtain ⟨W₀, hW₀u, hW₀fin⟩ := hp.2 C (isCountablePartition_disjointify D) hC_not
  let W : Set G := W₀ ∩ U
  obtain ⟨x, hxW, Z, hZW, hZinf, hxZ⟩ := isInfinitarySchur_iff.mp hu W (Filter.inter_mem hW₀u hUu)
  obtain ⟨n, hx_eq⟩ := henumG x
  refine hZinf (((Finset.range (n + 1)).finite_toSet.biUnion fun i _ => hW₀fin (i + 1)).subset ?_)
  intro y hyZ
  have hyW : y ∈ W := hZW hyZ
  have hyDn : y ∈ D n := by
    dsimp only [D]; rw [hx_eq, ite_eq_left_iff.mpr fun h => absurd hxW.2 h]
    exact ⟨hyW.2, (hxZ y hyZ).2⟩
  have hex : ∃ m : ℕ, y ∈ D m := ⟨n, hyDn⟩
  refine Set.mem_biUnion
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hyDn)))
    ⟨hyW.1, Nat.find_spec hex, fun hun => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨him, rfl⟩, hyi⟩ := hun
  exact Nat.find_min hex (Finset.mem_range.mp him) hyi

/-- Corollary of Proposition via `Ultrafilter.IsPPoint` on `ℕ`: for any
bijection `e : G ≃ ℕ` from a group `G`, the pushforward of an infinitary Schur ultrafilter is not
a P-point on `ℕ`. -/
theorem not_isPPoint_map_of_isInfinitarySchur {G : Type u} [Group G] (e : G ≃ ℕ)
    {u : Ultrafilter G} (hu : IsInfinitarySchur u) :
    ¬ (u.map e).IsPPoint := by
  have _ : Countable G := Countable.of_equiv ℕ e.symm
  rw [← isCountablePPoint_nat_iff, isCountablePPoint_map_equiv_iff]
  exact not_isCountablePPoint_of_isInfinitarySchur hu

/-- Claim: on a commutative group `G`, if `{y ∈ U | x * y ∈ U}` is finite for
every `x ∈ U`, then for each `x ∈ U` the set of `z ∈ U` whose multiplier fiber intersects that of
`x` is finite. -/
theorem finite_inter_leftMulSet_nonempty {G : Type u} [CommGroup G] {U : Set G}
    (hfin : ∀ x ∈ U, {y ∈ U | x * y ∈ U}.Finite) {x : G} (hx : x ∈ U) :
    {z ∈ U | ({y ∈ U | z * y ∈ U} ∩ {y ∈ U | x * y ∈ U}).Nonempty}.Finite := by
  refine ((hfin x hx).biUnion fun y hy => hfin y hy.1).subset ?_
  rintro z ⟨hzU, y, hyz, hyx⟩
  exact Set.mem_biUnion hyx ⟨hzU, by rw [mul_comm]; exact hyz.2⟩

private noncomputable def selectiveLayerStep {G : Type u} [Mul G] (U : Set G) (xSeq : ℕ → G)
    (prev : Set G) (last : Set G) : Set G := by
  classical
  exact {x ∈ U \ prev | ∃ z ∈ last,
    ({y ∈ U | x * y ∈ U} ∩ {y ∈ U | z * y ∈ U}).Nonempty} ∪
    if hex : ∃ m : ℕ, xSeq m ∉ prev then {xSeq (Nat.find hex)} else ∅

private noncomputable def selectiveLayerAux {G : Type u} [Mul G] (U : Set G) (xSeq : ℕ → G) :
    ℕ → Set G × Set G
  | 0 => (∅, {xSeq 0})
  | k + 1 =>
    let p := selectiveLayerAux U xSeq k
    let prev' := p.1 ∪ p.2
    (prev', selectiveLayerStep U xSeq prev' p.2)

private noncomputable def selectiveLayerSeq {G : Type u} [Mul G] (U : Set G) (xSeq : ℕ → G)
    (n : ℕ) : Set G :=
  (selectiveLayerAux U xSeq n).2

private lemma selectiveLayerAux_fst_eq {G : Type u} [Mul G] (U : Set G) (xSeq : ℕ → G) :
    ∀ n : ℕ, (selectiveLayerAux U xSeq n).1 = ⋃ j : Fin n, selectiveLayerSeq U xSeq j.1 :=
  fun n => by
  induction n with
  | zero => ext x; simp [selectiveLayerAux]
  | succ k ih =>
    ext x
    simp only [selectiveLayerAux, Set.mem_union, ih, Set.mem_iUnion, selectiveLayerSeq]
    refine ⟨?_, ?_⟩
    · rintro (⟨j, hxj⟩ | hxk)
      · exact ⟨j.castSucc, hxj⟩
      · exact ⟨Fin.last k, hxk⟩
    · rintro ⟨j, hxj⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun i hi => Or.inl ⟨i, hi⟩) j hxj

/-- Proposition: on a countable commutative group `G`, no free Schur ultrafilter
is countable selective. -/
theorem not_isCountableSelective_of_isFree_of_isSchur {G : Type u} [CommGroup G] [Countable G]
    {u : Ultrafilter G} (hfree : u.IsFree) (hu : IsSchur u) :
    ¬ IsCountableSelective u := by
  classical
  intro hsel
  have hnot_inf : ¬ IsInfinitarySchur u :=
    fun hinf => not_isCountablePPoint_of_isInfinitarySchur hinf hsel.isCountablePPoint
  obtain ⟨U, hUu, hLfin⟩ : ∃ U ∈ u, ∀ x ∈ U, {y ∈ U | x * y ∈ U}.Finite := by
    by_contra hall; push Not at hall
    refine hnot_inf (isInfinitarySchur_iff.mpr fun U hU => ?_)
    obtain ⟨x, hxU, hinfL⟩ := hall U hU
    exact ⟨x, hxU, {y ∈ U | x * y ∈ U}, fun _ hy => hy.1, hinfL, fun _ hy => hy.2⟩
  let L : G → Set G := fun x => {y ∈ U | x * y ∈ U}
  have hUinf : U.Infinite := fun hfin =>
    (Ultrafilter.isFree_iff_notMem_of_finite u).mp hfree U hfin hUu
  have _ : Infinite U := hUinf.to_subtype; have _ : Countable U := Subtype.countable
  obtain ⟨enumU, henumU⟩ := exists_surjective_nat U
  let xSeq : ℕ → G := fun m => (enumU m).1
  let B : ℕ → Set G := selectiveLayerSeq U xSeq
  have hB_zero : B 0 = {xSeq 0} := rfl
  have hB_succ : ∀ k : ℕ, B (k + 1) =
      {x ∈ U \ (⋃ j : Fin (k + 1), B j.1) | ∃ z ∈ B k, (L x ∩ L z).Nonempty} ∪
        (if hex : ∃ m : ℕ, xSeq m ∉ ⋃ j : Fin (k + 1), B j.1 then
          {xSeq (Nat.find hex)} else ∅) := fun k => by
    have hfst : (selectiveLayerAux U xSeq (k + 1)).1 = ⋃ j : Fin (k + 1), B j.1 :=
      selectiveLayerAux_fst_eq U xSeq (k + 1)
    change selectiveLayerStep U xSeq (selectiveLayerAux U xSeq (k + 1)).1 (B k) = _
    rw [hfst]; rfl
  have hBU_fin : ∀ n : ℕ, B n ⊆ U ∧ (B n).Finite := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [hB_zero]; exact ⟨Set.singleton_subset_iff.mpr (enumU 0).2, Set.finite_singleton _⟩
      | succ k =>
        rw [hB_succ k]
        have hk := ih k (Nat.lt_succ_self k)
        have hnbhd_fin :
            {x ∈ U \ (⋃ j : Fin (k + 1), B j.1) | ∃ z ∈ B k, (L x ∩ L z).Nonempty}.Finite :=
          (hk.2.biUnion fun z hz => finite_inter_leftMulSet_nonempty hLfin (hk.1 hz)).subset
            fun _ ⟨⟨hxU, _⟩, z, hzBk, hne⟩ => Set.mem_biUnion hzBk ⟨hxU, hne⟩
        refine ⟨?_, hnbhd_fin.union (by split_ifs <;> simp)⟩
        rintro x (hx | hx)
        · exact hx.1.1
        · split_ifs at hx with hex
          · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact (enumU _).2
          · exact False.elim hx
  have hBdisj : Pairwise fun m n : ℕ => Disjoint (B m) (B n) := by
    have hlt : ∀ m n : ℕ, m < n → Disjoint (B m) (B n) := by
      intro m n hmn; cases n with
      | zero => omega
      | succ k =>
        rw [hB_succ k]
        refine Set.disjoint_left.mpr fun x hxm hxk => ?_
        have hxprev : x ∈ ⋃ j : Fin (k + 1), B j.1 := Set.mem_iUnion.mpr ⟨⟨m, hmn⟩, hxm⟩
        rcases hxk with hxnb | hxpick
        · exact hxnb.1.2 hxprev
        · split_ifs at hxpick with hex
          · rw [Set.mem_singleton_iff] at hxpick; exact Nat.find_spec hex (hxpick ▸ hxprev)
          · exact hxpick
    intro m n hmn; rcases lt_trichotomy m n with h | rfl | h
    · exact hlt m n h
    · exact absurd rfl hmn
    · exact (hlt n m h).symm
  have hxSeq_cov : ∀ m : ℕ, ∃ i : ℕ, xSeq m ∈ B i := fun m => by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h0 : m = 0
      · subst h0; exact ⟨0, by rw [hB_zero]; exact Set.mem_singleton _⟩
      · let fIdx : Fin m → ℕ := fun r => Classical.choose (ih r.1 r.2)
        let K := Finset.univ.sup fIdx
        have hK : ∀ m' < m, xSeq m' ∈ ⋃ j : Fin (K + 1), B j.1 := fun m' hm' => by
          have hi : xSeq m' ∈ B (fIdx ⟨m', hm'⟩) := Classical.choose_spec (ih m' hm')
          have hle : fIdx ⟨m', hm'⟩ ≤ K :=
            Finset.le_sup (f := fIdx) (Finset.mem_univ (⟨m', hm'⟩ : Fin m))
          exact Set.mem_iUnion.mpr ⟨⟨_, Nat.lt_succ_of_le hle⟩, hi⟩
        by_cases hxprev : xSeq m ∈ ⋃ j : Fin (K + 1), B j.1
        · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxprev; exact ⟨j.1, hxj⟩
        · have hex : ∃ m₀ : ℕ, xSeq m₀ ∉ ⋃ j : Fin (K + 1), B j.1 := ⟨m, hxprev⟩
          have hj_eq : Nat.find hex = m := le_antisymm (Nat.find_min' hex hxprev) <|
            by_contra fun hlt => Nat.find_spec hex (hK _ (not_le.mp hlt))
          refine ⟨K + 1, ?_⟩
          rw [hB_succ K]
          exact Or.inr (by rw [dite_eq_left hex, hj_eq]; exact Set.mem_singleton _)
  have hBcov : (⋃ n : ℕ, B n) = U := by
    ext x; refine ⟨fun hx => ?_, fun hxU => ?_⟩
    · obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx; exact (hBU_fin n).1 hxn
    · obtain ⟨m, hm⟩ := henumU ⟨x, hxU⟩
      obtain ⟨i, hxi⟩ := hxSeq_cov m
      have hxeq : xSeq m = x := congrArg Subtype.val hm
      rw [hxeq] at hxi; exact Set.mem_iUnion.mpr ⟨i, hxi⟩
  have hB_adj : ∀ m n : ℕ, m + 2 ≤ n → ∀ z ∈ B m, ∀ x ∈ B n, Disjoint (L x) (L z) := by
    intro m n hmn z hzBm x hxBn
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]; intro hne
    have hx_not_prev : x ∉ ⋃ j : Fin (m + 1), B j.1 := fun hun => by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hun
      exact Set.disjoint_left.mp (hBdisj (show j.1 ≠ n by have := j.2; omega)) hxj hxBn
    have hxBm1 : x ∈ B (m + 1) := by
      rw [hB_succ m]; exact Or.inl ⟨⟨(hBU_fin n).1 hxBn, hx_not_prev⟩, z, hzBm, hne⟩
    exact Set.disjoint_left.mp (hBdisj (by omega : m + 1 ≠ n)) hxBm1 hxBn
  let C : ℕ → Set G := fun n => ⋃ x ∈ B n, L x
  have hCfin : ∀ n : ℕ, (C n).Finite :=
    fun n => (hBU_fin n).2.biUnion fun x hx => hLfin x ((hBU_fin n).1 hx)
  have hC_disj_far : ∀ m n : ℕ, m + 2 ≤ n → Disjoint (C m) (C n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun y hym hyn => ?_
    obtain ⟨z, hzBm, hyLz⟩ := Set.mem_iUnion₂.mp hym
    obtain ⟨x, hxBn, hyLx⟩ := Set.mem_iUnion₂.mp hyn
    exact Set.disjoint_left.mp (hB_adj m n hmn z hzBm x hxBn) hyLx hyLz
  have hYU : {y ∈ U | ∃ x ∈ U, x * y ∈ U} ∈ u := isSchur_iff_right_mul_set_mem.mp hu U hUu
  have hYU_sub : {y ∈ U | ∃ x ∈ U, x * y ∈ U} ⊆
      (⋃ k : ℕ, C (2 * k + 0)) ∪ ⋃ k : ℕ, C (2 * k + 1) := by
    rintro y ⟨hyU, x, hxU, hxyU⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hBcov.symm ▸ hxU)
    have hyCn : y ∈ C n := Set.mem_biUnion hxn ⟨hyU, hxyU⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k, by simpa using hyCn⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hyCn⟩)
  have hsel_parity : ∀ r : ℕ, r ≤ 1 → (⋃ k : ℕ, C (2 * k + r)) ∈ u → False := by
    intro r _ hWu
    let W : Set G := ⋃ k : ℕ, C (2 * k + r)
    let P : ℕ → Set G := fun n => match n with | 0 => Wᶜ | k + 1 => C (2 * k + r)
    have hP_lt : ∀ i j : ℕ, i < j → Disjoint (P i) (P j) := by
      intro i j hlt; cases i <;> cases j
      · omega
      · exact Set.disjoint_left.mpr fun _ hyWc hyCk => hyWc (Set.mem_iUnion.mpr ⟨_, hyCk⟩)
      · omega
      · exact hC_disj_far _ _ (by omega)
    have hP_part : IsCountablePartition P := by
      refine ⟨fun i j hij => ?_, ?_⟩
      · rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hP_lt i j hlt
        · exact absurd rfl hij
        · exact (hP_lt j i hgt).symm
      · ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact if hyW : y ∈ W then let ⟨k, hyk⟩ := Set.mem_iUnion.mp hyW; ⟨k + 1, hyk⟩ else ⟨0, hyW⟩
    have hP_not : ∀ n : ℕ, P n ∉ u := fun n => by
      cases n with
      | zero => exact fun hc => u.compl_mem_iff_notMem.mp hc hWu
      | succ k => exact (Ultrafilter.isFree_iff_notMem_of_finite u).mp hfree _ (hCfin (2 * k + r))
    obtain ⟨F, hFu, hFsub⟩ := hsel.2 P hP_part hP_not
    let V : Set G := U ∩ F ∩ W
    have hVu : V ∈ u := Filter.inter_mem (Filter.inter_mem hUu hFu) hWu
    obtain ⟨x, hxV, hgt⟩ := exists_mem_encard_mul_gt_of_commGroup hfree hu hVu 3
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hBcov.symm ▸ hxV.1.1)
    let Kset : Finset ℕ := {m / 2 - 1, m / 2, m / 2 + 1}
    have hVfiber_sub : {y ∈ V | x * y ∈ V} ⊆ ⋃ k ∈ Kset, (F ∩ C (2 * k + r)) := by
      rintro y ⟨⟨⟨hyU, hyF⟩, hyW⟩, ⟨⟨hxyU, _⟩, _⟩⟩
      obtain ⟨k, hyCk⟩ := Set.mem_iUnion.mp hyW
      have hyCm : y ∈ C m := Set.mem_biUnion hxm ⟨hyU, hxyU⟩
      have hk_near : ¬ (m + 2 ≤ 2 * k + r ∨ 2 * k + r + 2 ≤ m) := by
        rintro (h1 | h2)
        · exact Set.disjoint_left.mp (hC_disj_far m (2 * k + r) h1) hyCm hyCk
        · exact Set.disjoint_left.mp (hC_disj_far (2 * k + r) m h2) hyCk hyCm
      have hk_mem : k ∈ Kset := by
        change k ∈ ({m / 2 - 1, m / 2, m / 2 + 1} : Finset ℕ)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact Set.mem_biUnion hk_mem ⟨hyF, hyCk⟩
    have hle_enc : {y ∈ V | x * y ∈ V}.encard ≤ 3 := by
      calc {y ∈ V | x * y ∈ V}.encard
          ≤ (⋃ k ∈ Kset, (F ∩ C (2 * k + r))).encard := Set.encard_le_encard hVfiber_sub
        _ ≤ ∑ k ∈ Kset, (F ∩ C (2 * k + r)).encard := Finset.set_encard_biUnion_le Kset _
        _ ≤ ∑ _k ∈ Kset, (1 : ℕ∞) := Finset.sum_le_sum fun k _ =>
            Set.encard_le_one_iff_subsingleton.mpr (hFsub (k + 1))
        _ = Kset.card := by simp
        _ ≤ 3 := Nat.cast_le.mpr <|
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))
    exact not_lt_of_ge hle_enc hgt
  rcases Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hYU hYU_sub) with h0 | h1
  · exact hsel_parity 0 (by omega) h0
  · exact hsel_parity 1 (by omega) h1

/-- Corollary of Proposition via `Ultrafilter.IsSelective` on `ℕ`: for any
bijection `e : G ≃ ℕ` from a commutative group `G`, the pushforward of a free Schur ultrafilter is
not selective on `ℕ`. -/
theorem not_isSelective_map_of_isFree_of_isSchur {G : Type u} [CommGroup G] (e : G ≃ ℕ)
    {u : Ultrafilter G} (hfree : u.IsFree) (hu : IsSchur u) :
    ¬ (u.map e).IsSelective := by
  have _ : Countable G := Countable.of_equiv ℕ e.symm
  rw [← isCountableSelective_nat_iff, isCountableSelective_map_equiv_iff]
  exact not_isCountableSelective_of_isFree_of_isSchur hfree hu

/-! ### Open Problems 3.15 and 3.16 -/

/-- Open Problem: existence of a free Schur ultrafilter on `G` that is not
infinitary Schur. -/
def ExistsFreeNonInfinitarySchur (G : Type u) [Group G] : Prop :=
  ∃ u : Ultrafilter G, u.IsFree ∧ IsSchur u ∧ ¬ IsInfinitarySchur u

theorem existsFreeNonInfinitarySchur_def (G : Type u) [Group G] :
    ExistsFreeNonInfinitarySchur G =
      (∃ u : Ultrafilter G, u.IsFree ∧ IsSchur u ∧ ¬ IsInfinitarySchur u) := by rfl

@[simp, grind =]
theorem existsFreeNonInfinitarySchur_iff {G : Type u} [Group G] :
    ExistsFreeNonInfinitarySchur G ↔
      ∃ u : Ultrafilter G, u.IsFree ∧ IsSchur u ∧ ¬ IsInfinitarySchur u := Iff.rfl

/-- Open Problem: existence of a free Schur ultrafilter on `Multiplicative ℤ`
that is a countable P-point. -/
def ExistsFreeSchurPPointInt : Prop :=
  ∃ u : Ultrafilter (Multiplicative ℤ), u.IsFree ∧ IsSchur u ∧ IsCountablePPoint u

theorem existsFreeSchurPPointInt_def :
    ExistsFreeSchurPPointInt =
      (∃ u : Ultrafilter (Multiplicative ℤ), u.IsFree ∧ IsSchur u ∧ IsCountablePPoint u) := by rfl

@[simp, grind =]
theorem existsFreeSchurPPointInt_iff :
    ExistsFreeSchurPPointInt ↔
      ∃ u : Ultrafilter (Multiplicative ℤ), u.IsFree ∧ IsSchur u ∧ IsCountablePPoint u := Iff.rfl

/-- A positive answer to Problem implies a positive answer to Problem on `Multiplicative ℤ`. -/
theorem existsFreeSchurPPointInt_imp_existsFreeNonInfinitarySchur :
    ExistsFreeSchurPPointInt → ExistsFreeNonInfinitarySchur (Multiplicative ℤ) := by
  have _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  rintro ⟨u, hfree, hu, hp⟩
  exact ⟨u, hfree, hu, fun hinf => not_isCountablePPoint_of_isInfinitarySchur hinf hp⟩

end Papers.arxiv_2409_07280
