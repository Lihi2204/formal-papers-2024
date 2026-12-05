module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2402_08501.VerbalSeries
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2402_08501.PermPrelims

/-!
# Power Subgroups and the Identities `M₁ = M₀²` and `M₂ = M₁^{e_d}`

This module formalizes power subgroups and Lemmas 16 and 17 from Section 4 (lines 628–670) of
Delizia, Garciarena, and Noce (*On verbal subgroups of the group of automorphisms of regular
rooted trees*, `arXiv:2402.08501`):

1. **Power subgroups (`powerSubgroup H n`)**:
   the subgroup $H^n = \langle h^n \mid h \in H \rangle$, normality and full invariance,
   `powerSubgroup ⊤ n = Group.verbalSubgroup G {FreeGroup.exponentWord n}`, and commutation with
   `TreeAut.branchingProduct`.
2. **Lemma 16 (`M1=M02`)**:
   for all $d$, $M_0^2 = M_1$, i.e.
   $(\mathrm{Aut}\,\mathcal{T}_d)^2 = (\mathrm{Aut}\,\mathcal{T}_d)'$.
3. **Lemma 17 (`M2=M1ed`)**:
   for odd $d \ge 3$, $M_2 = M_1^{e_d}$ where
   $e_d = \mathrm{Monoid.exponent}\;(\mathrm{alternatingGroup}\;(\mathrm{Fin}\;d))$.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08501.powerSubgroup`
- `Papers.arxiv_2402_08501.instNormalPowerSubgroup`
- `Papers.arxiv_2402_08501.isFullyInvariant_powerSubgroup`
- `Papers.arxiv_2402_08501.powerSubgroup_top_eq_verbalSubgroup_exponentWord`
- `Papers.arxiv_2402_08501.powerSubgroup_branchingProduct`
- `Papers.arxiv_2402_08501.verbalSeries_one_eq_powerSubgroup_zero`
- `Papers.arxiv_2402_08501.verbalSeries_two_eq_powerSubgroup_one`

## Source correspondence

- `survey.tex`, Section 4 (Verbal subgroups, lines 628–670):
  Lemma 16 ($M_1 = M_0^2$) and Lemma 17 ($M_2 = M_1^{e_d}$).

## Formalization notes

- Proof of Lemma 17 (`survey.tex` line 656): cites Lemma 10(iii) rather than Lemma 10(ii) when
  permuting coordinates of $(\tau, \dots, \tau, 1)$ to form $(\tau, \tau, 1, \dots, 1)$.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Power Subgroups and Branching Products -/

section PowerSubgroup

/-- The $n$-th power subgroup $H^n := \langle h^n \mid h \in H \rangle$ of `H : Subgroup G`. -/
def powerSubgroup {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) : Subgroup G :=
  Subgroup.closure {x : G | ∃ h ∈ H, h ^ n = x}

/-- Definitional unfolding of `powerSubgroup`. -/
theorem powerSubgroup_def {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    powerSubgroup H n = Subgroup.closure {x : G | ∃ h ∈ H, h ^ n = x} := by rfl

/-- Any $n$-th power `h ^ n` of `h ∈ H` lies in `powerSubgroup H n`. -/
theorem pow_mem_powerSubgroup {G : Type*} [Group G] {H : Subgroup G} {h : G}
    (hh : h ∈ H) (n : ℕ) : h ^ n ∈ powerSubgroup H n :=
  Subgroup.subset_closure ⟨h, hh, rfl⟩

/-- `powerSubgroup H n` is contained in `H`. -/
theorem powerSubgroup_le {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    powerSubgroup H n ≤ H := by
  rw [powerSubgroup_def, Subgroup.closure_le]
  rintro x ⟨h, hh, rfl⟩
  exact H.pow_mem hh n

/-- `powerSubgroup` is monotone in the subgroup argument. -/
theorem powerSubgroup_mono {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) (n : ℕ) :
    powerSubgroup H n ≤ powerSubgroup K n := by
  rw [powerSubgroup_def, powerSubgroup_def, Subgroup.closure_le]
  rintro x ⟨h, hh, rfl⟩
  exact pow_mem_powerSubgroup (hHK hh) n

/-- Any homomorphism maps `powerSubgroup H n` into `powerSubgroup (H.map φ) n`. -/
theorem map_powerSubgroup_le {G K : Type*} [Group G] [Group K] (φ : G →* K)
    (H : Subgroup G) (n : ℕ) :
    (powerSubgroup H n).map φ ≤ powerSubgroup (H.map φ) n := by
  rw [Subgroup.map_le_iff_le_comap, powerSubgroup_def, Subgroup.closure_le]
  rintro x ⟨h, hh, rfl⟩
  change φ (h ^ n) ∈ powerSubgroup (H.map φ) n
  rw [map_pow]
  exact pow_mem_powerSubgroup (Subgroup.mem_map_of_mem φ hh) n

/-- If `H` is normal in `G`, then `powerSubgroup H n` is normal in `G`. -/
instance instNormalPowerSubgroup {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (n : ℕ) :
    (powerSubgroup H n).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hmap := map_powerSubgroup_le (MulAut.conj g).toMonoidHom H n
  have hle : H.map (MulAut.conj g).toMonoidHom ≤ H :=
    Subgroup.map_le_iff_le_comap.mpr fun h hh ↦ by
      simpa [MulAut.conj_apply] using (inferInstance : H.Normal).conj_mem h hh g
  exact (hmap.trans (powerSubgroup_mono hle n)) ⟨x, hx, rfl⟩

/-- If `H` is fully invariant in `G`, then `powerSubgroup H n` is fully invariant in `G`. -/
theorem isFullyInvariant_powerSubgroup {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsFullyInvariant H) (n : ℕ) : IsFullyInvariant (powerSubgroup H n) := by
  rw [isFullyInvariant_def] at hH ⊢
  intro φ
  exact (map_powerSubgroup_le φ H n).trans (powerSubgroup_mono (hH φ) n)

/-- `powerSubgroup ⊤ n` equals `Group.verbalSubgroup G {FreeGroup.exponentWord n}`. -/
theorem powerSubgroup_top_eq_verbalSubgroup_exponentWord (G : Type*) [Group G] (n : ℕ) :
    powerSubgroup (⊤ : Subgroup G) n = Group.verbalSubgroup G {FreeGroup.exponentWord n} := by
  rw [powerSubgroup_def, Group.verbalSubgroup_eq_closure]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Subgroup.mem_top, true_and, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, Set.mem_range]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨FreeGroup.exponentWord n, rfl, fun _ ↦ h, by
    simpa [FreeGroup.evalWord_exponentWord] using hh⟩, ?_⟩
  rintro ⟨w, rfl, g, hg⟩
  exact ⟨g 0, by simpa [FreeGroup.evalWord_exponentWord] using hg⟩

private lemma single_coord_wreathPair_mem_branchingProduct {d : ℕ} {K : Subgroup (TreeAut (Fin d))}
    (k : Fin d) {h : TreeAut (Fin d)} (hh : h ∈ K) :
    wreathPair (fun j : Fin d ↦ if j = k then h else 1) 1 ∈ TreeAut.branchingProduct K := by
  rw [mem_branchingProduct_iff_wreathPair]
  refine ⟨rfl, fun j ↦ ?_⟩
  split_ifs
  · exact hh
  · exact K.one_mem

private lemma list_prod_single_coord_wreathPair {d : ℕ} (f : Fin d → TreeAut (Fin d)) :
    ((List.finRange d).map
        (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1)).prod =
      wreathPair f 1 := by
  have hmap :
      (List.finRange d).map
          (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1) =
        ((List.finRange d).map (fun k j : Fin d ↦ if j = k then f k else 1)).map
          (fun g ↦ wreathPair g 1) := by
    rw [List.map_map]; rfl
  rw [hmap, wreathPair_listProd, wreathPair_eq_iff]
  refine ⟨funext fun j ↦ ?_, rfl⟩
  have haux : ∀ L : List (Fin d), L.Nodup →
      (L.map (fun k ↦ if j = k then f k else 1)).prod = if j ∈ L then f j else 1 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.prod_cons, ih hL.2]
      by_cases hjx : j = x
      · subst hjx; simp [hL.1]
      · simp [hjx]
  have hmem := haux (List.finRange d) (List.nodup_finRange d)
  simp only [List.mem_finRange, ite_true] at hmem
  simpa [List.map_map, Function.comp_def] using hmem

/-- `powerSubgroup` commutes with `TreeAut.branchingProduct` on `TreeAut (Fin d)`. -/
theorem powerSubgroup_branchingProduct {d : ℕ} (K : Subgroup (TreeAut (Fin d))) (n : ℕ) :
    powerSubgroup (TreeAut.branchingProduct K) n =
      TreeAut.branchingProduct (powerSubgroup K n) := by
  refine le_antisymm ?_ ?_
  · rw [powerSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
    rw [mem_branchingProduct_iff_wreathPair] at hg
    obtain ⟨rfl, hf⟩ := hg
    rw [wreathPair_pow_eq, one_pow, SetLike.mem_coe, mem_branchingProduct_iff_wreathPair]
    refine ⟨rfl, fun x ↦ ?_⟩
    have hmap : ((List.range n).map (fun _ ↦ f x)).prod = f x ^ n := by
      clear hf
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, pow_succ]
    simp only [inv_one, one_pow, Equiv.Perm.coe_one, id_eq, hmap]
    exact pow_mem_powerSubgroup (hf x) n
  · intro z hz
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = z := ⟨_, _, wreathPair_firstLevelPerm_inv z⟩
    rw [mem_branchingProduct_iff_wreathPair] at hz
    obtain ⟨rfl, hf⟩ := hz
    rw [← list_prod_single_coord_wreathPair f]
    refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
    rw [List.mem_map] at hy
    obtain ⟨k, _, rfl⟩ := hy
    let ι : TreeAut (Fin d) →* TreeAut (Fin d) :=
      { toFun := fun h ↦ wreathPair (fun j : Fin d ↦ if j = k then h else 1) 1
        map_one' :=
          (wreathPair_eq_iff.mpr ⟨funext fun j ↦ by split_ifs <;> rfl, rfl⟩).trans wreathPair_one
        map_mul' := fun h₁ h₂ ↦ by
          simp only [wreathPair_mul, inv_one, Equiv.Perm.coe_one, id_eq, one_mul]
          refine congrArg (wreathPair · 1) (funext fun j ↦ ?_)
          split_ifs <;> simp }
    have hle : (powerSubgroup K n).map ι ≤ powerSubgroup (TreeAut.branchingProduct K) n := by
      have hmap := map_powerSubgroup_le ι K n
      have hK : K.map ι ≤ TreeAut.branchingProduct K := by
        rintro _ ⟨h, hh, rfl⟩
        exact single_coord_wreathPair_mem_branchingProduct k hh
      exact hmap.trans (powerSubgroup_mono hK n)
    exact hle ⟨f k, hf k, rfl⟩

/-- `powerSubgroup` commutes with iterated `TreeAut.branchingProduct`. -/
theorem powerSubgroup_iterate_branchingProduct {d : ℕ} (K : Subgroup (TreeAut (Fin d)))
    (k n : ℕ) :
    powerSubgroup (Nat.iterate TreeAut.branchingProduct k K) n =
      Nat.iterate TreeAut.branchingProduct k (powerSubgroup K n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      powerSubgroup_branchingProduct, ih]

end PowerSubgroup

/-! ### 2. Lemma 16 (`M₁ = M₀²`) and Lemma 17 (`M₂ = M₁^{e_d}`) -/

section Lemmas16And17

/-- In any group, the derived subgroup is contained in the subgroup generated by squares. -/
theorem commutator_le_powerSubgroup_top_two (G : Type*) [Group G] :
    commutator G ≤ powerSubgroup (⊤ : Subgroup G) 2 := by
  rw [commutator_eq_closure_paperComm, Subgroup.closure_le]
  rintro _ ⟨g, h, rfl⟩
  have hsq : g⁻¹ ^ 2 * (g * h⁻¹) ^ 2 * h ^ 2 = paperComm g h := by
    simp [paperComm_def, pow_two, mul_assoc]
  rw [← hsq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (pow_mem_powerSubgroup (Subgroup.mem_top _) 2)
    (pow_mem_powerSubgroup (Subgroup.mem_top _) 2))
    (pow_mem_powerSubgroup (Subgroup.mem_top _) 2)

/-- **Lemma 16** (`M1=M02`): for every $d$, $M_0^2 = M_1$, i.e.
$(\mathrm{Aut}\,\mathcal{T}_d)^2 = (\mathrm{Aut}\,\mathcal{T}_d)'$. -/
theorem verbalSeries_one_eq_powerSubgroup_zero (d : ℕ) :
    powerSubgroup (verbalSeries d 0) 2 = verbalSeries d 1 := by
  rw [verbalSeries_zero, verbalSeries_one]
  refine le_antisymm ?_ (commutator_le_powerSubgroup_top_two (TreeAut (Fin d)))
  rw [powerSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, _, rfl⟩
  rw [SetLike.mem_coe, commutator_eq_ker_parityHom, MonoidHom.mem_ker, map_pow, parityHom_sq]

private lemma list_range_map_const_prod {M : Type*} [Monoid M] (n : ℕ) (x : M) :
    ((List.range n).map (fun _ ↦ x)).prod = x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, pow_succ]

private lemma list_countP_or_eq_add {α : Type*} (p q : α → Bool) (L : List α)
    (hdisj : ∀ a ∈ L, ¬(p a = true ∧ q a = true)) :
    L.countP (fun a ↦ p a || q a) = L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
      ih (fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx))]
    have hna := hdisj a List.mem_cons_self
    by_cases hpa : p a = true <;> by_cases hqa : q a = true
    · exact absurd ⟨hpa, hqa⟩ hna
    · have hqb : q a = false := Bool.eq_false_iff.mpr hqa
      simp [hpa, hqb]; omega
    · have hpb : p a = false := Bool.eq_false_iff.mpr hpa
      simp [hpb, hqa]; omega
    · have hpb : p a = false := Bool.eq_false_iff.mpr hpa
      have hqb : q a = false := Bool.eq_false_iff.mpr hqa
      simp [hpb, hqb]

private lemma list_prod_ite_pow {α M : Type*} [Monoid M] (p : α → Bool) (τ : M) (L : List α) :
    (L.map (fun a ↦ if p a then τ else 1)).prod = τ ^ (L.countP p) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons, ih]
    by_cases hp : p a
    · simp [hp, pow_succ']
    · simp [hp]

private lemma pow_eq_ite_of_sq_eq_one {M : Type*} [Monoid M] {τ : M} (hτ : τ ^ 2 = 1) (n : ℕ) :
    τ ^ n = if n % 2 = 1 then τ else 1 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, hτ, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma countP_range_eq_one {m a : ℕ} (ha : a < m) :
    (List.range m).countP (fun r ↦ decide (r = a)) = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · have hne : (m = a) = False := eq_false (by omega)
      simp [ih hlt, hne]
    · have h0 : (List.range a).countP (fun r ↦ decide (r = a)) = 0 :=
        List.countP_eq_zero.mpr fun r hr ↦ by
          rw [List.mem_range] at hr
          simp [Nat.ne_of_lt hr]
      rw [h0, zero_add]
      simp

private lemma countP_finRange_eq_one {d a : ℕ} (ha : a < d) :
    (List.finRange d).countP (fun i : Fin d ↦ decide (i.1 = a)) = 1 := by
  have haux : ∀ (L : List (Fin d)) (x : Fin d), L.Nodup →
      L.countP (fun i : Fin d ↦ decide (i = x)) = if x ∈ L then 1 else 0 := by
    intro L x hL
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.nodup_cons] at hL
      rw [List.countP_cons, ih hL.2]
      by_cases hyx : y = x
      · subst hyx; simp [hL.1]
      · have hxy : x ≠ y := fun h ↦ hyx h.symm
        simp [hyx, hxy]
  have hcongr : (fun i : Fin d ↦ decide (i.1 = a)) =
      fun i : Fin d ↦ decide (i = ⟨a, ha⟩) := by
    funext i; simp [Fin.ext_iff]
  rw [hcongr, haux (List.finRange d) ⟨a, ha⟩ (List.nodup_finRange d)]
  simp

private lemma finRotate_inv_pow_apply {m : ℕ} [NeZero m] (r : ℕ) (a : Fin m) :
    ((finRotate m)⁻¹ ^ r) a = a - Fin.ofNat m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsucc : Fin.ofNat m r + 1 = Fin.ofNat m (r + 1) := Fin.ext (by
      simp [Fin.val_add, Nat.add_mod])
    rw [pow_succ', Equiv.Perm.mul_apply, ih, show (finRotate m)⁻¹ = (finRotate m).symm from rfl,
      finRotate_symm_apply, sub_sub, hsucc]

private lemma finRotate_pow_self_eq_one {m : ℕ} (hm : 1 ≤ m) : finRotate m ^ m = 1 := by
  have : NeZero m := ⟨by omega⟩
  apply inv_injective
  rw [inv_one, ← inv_pow]
  ext a
  have hm_cast : Fin.ofNat m m = 0 := Fin.ext (by simp)
  rw [finRotate_inv_pow_apply, hm_cast, sub_zero, Equiv.Perm.one_apply]

private lemma sign_finRotate_of_even {m : ℕ} (hm : 1 ≤ m) (heven : 2 ∣ m) :
    (finRotate m).sign = -1 := by
  rw [sign_finRotate]
  obtain ⟨t, rfl⟩ := heven
  have ht : 1 ≤ t := by omega
  rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
    one_mul, pow_one]

private def intervalSliceEquiv (d a₀ m : ℕ) (h : a₀ + m ≤ d) :
    Fin m ≃ Subtype (fun x : Fin d ↦ a₀ ≤ x.1 ∧ x.1 < a₀ + m) where
  toFun i := ⟨⟨a₀ + i.1, by have hi := i.2; omega⟩,
    ⟨Nat.le_add_right a₀ i.1, Nat.add_lt_add_left i.2 a₀⟩⟩
  invFun x := ⟨x.1.1 - a₀, by have hx := x.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (Fin.ext (by have hx := x.2; dsimp; omega))

private lemma intervalCycle_pow_eq_one {d a₀ m : ℕ} (hm : 1 ≤ m) (h : a₀ + m ≤ d) :
    ((finRotate m).extendDomain (intervalSliceEquiv d a₀ m h)) ^ m = 1 := by
  let e := intervalSliceEquiv d a₀ m h
  change Equiv.Perm.extendDomainHom e (finRotate m) ^ m = 1
  rw [← map_pow, finRotate_pow_self_eq_one hm, map_one]

private lemma intervalCycle_inv_pow_of_mem {d a₀ m : ℕ} [NeZero m] (h : a₀ + m ≤ d)
    {i : Fin d} (hi : a₀ ≤ i.1 ∧ i.1 < a₀ + m) (r : ℕ) :
    let c := (finRotate m).extendDomain (intervalSliceEquiv d a₀ m h)
    ((c⁻¹ ^ r) i).1 =
      a₀ + ((⟨i.1 - a₀, by omega⟩ - Fin.ofNat m r : Fin m) : ℕ) := by
  intro c
  let e := intervalSliceEquiv d a₀ m h
  have hc_inv : c⁻¹ ^ r = Equiv.Perm.extendDomainHom e ((finRotate m)⁻¹ ^ r) := by
    rw [map_pow, map_inv]; rfl
  have hi_eq : i = (e ⟨i.1 - a₀, by omega⟩).1 := Fin.ext (by dsimp [e, intervalSliceEquiv]; omega)
  rw [hc_inv, Equiv.Perm.extendDomainHom_apply]
  conv_lhs => arg 1; arg 2; rw [hi_eq]
  rw [Equiv.Perm.extendDomain_apply_image, finRotate_inv_pow_apply]
  rfl

private lemma disjoint_perm_inv_pow_apply_left {α : Type*} {c₁ c₂ : Equiv.Perm α}
    (hdisj : c₁.Disjoint c₂) (r : ℕ) {i : α} (hc₂ : c₂ i = i) :
    ((c₁ * c₂)⁻¹ ^ r) i = (c₁⁻¹ ^ r) i := by
  have hcomm : Commute c₁⁻¹ c₂⁻¹ := (hdisj.inv_left.inv_right).commute
  have hc₂inv : c₂⁻¹ i = i := (Equiv.Perm.inv_eq_iff_eq).mpr hc₂.symm
  rw [mul_inv_rev, ← hcomm.eq, hcomm.mul_pow, Equiv.Perm.mul_apply]
  have hfix : ∀ n : ℕ, (c₂⁻¹ ^ n) i = i := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hc₂inv]
  rw [hfix r]

private lemma disjoint_perm_inv_pow_apply_right {α : Type*} {c₁ c₂ : Equiv.Perm α}
    (hdisj : c₁.Disjoint c₂) (r : ℕ) {i : α} (hc₁ : c₁ i = i) :
    ((c₁ * c₂)⁻¹ ^ r) i = (c₂⁻¹ ^ r) i := by
  have hcomm := hdisj.commute
  rw [hcomm.eq]
  exact disjoint_perm_inv_pow_apply_left hdisj.symm r hc₁

/-- **Lemma 17** (`M2=M1ed`): for odd $d \ge 3$, $M_2 = M_1^{e_d}$, where
$e_d = \mathrm{Monoid.exponent}\;(\mathrm{alternatingGroup}\;(\mathrm{Fin}\;d))$. -/
theorem verbalSeries_two_eq_powerSubgroup_one {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    powerSubgroup (verbalSeries d 1) (Monoid.exponent (alternatingGroup (Fin d))) =
      verbalSeries d 2 := by
  let ed := Monoid.exponent (alternatingGroup (Fin d))
  refine le_antisymm ?_ ?_
  · rw [powerSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [verbalSeries_one] at hg
    rw [verbalSeries_two, SetLike.mem_coe, Subgroup.mem_inf]
    refine ⟨(commutator (TreeAut (Fin d))).pow_mem hg ed, (TreeAut.mem_levelStabilizer_one_iff).mpr
      ⟨Subgroup.mem_top _, ?_⟩⟩
    rw [TreeAut.firstLevelPerm_pow]
    have hg_rec : wreathPair (fun y ↦ g.restrictLetter (g.firstLevelPerm.symm y))
        g.firstLevelPerm = g := wreathPair_firstLevelPerm_inv g
    have hσ_alt : g.firstLevelPerm ∈ alternatingGroup (Fin d) :=
      (mem_commutator_wreathPair_iff.mp (hg_rec.symm ▸ hg)).2
    have hpow := Monoid.pow_exponent_eq_one (⟨g.firstLevelPerm, hσ_alt⟩ : alternatingGroup (Fin d))
    exact congrArg Subtype.val hpow
  · let k := Nat.log 2 d
    have hlog := exists_two_pow_mul_odd_exponent_alternatingGroup hd hodd
    obtain ⟨hk1, hk_lo, _, hcase1, hcase2⟩ := hlog
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let τ : TreeAut (Fin d) := rootedPermHom (Equiv.swap i₀ i₁)
    have hτ_sq : τ ^ 2 = 1 := by
      rw [← map_pow, pow_two, Equiv.swap_mul_self, map_one]
    have hτ_not : τ ∉ commutator (TreeAut (Fin d)) := by
      intro hmem
      dsimp only [τ] at hmem
      rw [rootedPermHom_apply, mem_commutator_wreathPair_iff] at hmem
      have hs : (Equiv.swap i₀ i₁).sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem.2
      rw [Equiv.Perm.sign_swap hi₀₁] at hs
      exact absurd hs (by decide)
    let h₀ := wreathPair (fun i : Fin d ↦ if i.1 < 2 ^ k then τ else 1) 1
    have hh₀_mem : h₀ ∈ powerSubgroup (verbalSeries d 1) ed := by
      by_cases hdk : d = 2 ^ k + 1
      · obtain ⟨o, ho, he_eq⟩ := hcase1 hdk
        let m := 2 ^ (k - 1)
        have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
        have h2m : 2 * m = 2 ^ k := by
          dsimp [m]; rw [mul_comm, ← pow_succ]; congr 1; omega
        have hm_lt : m < 2 ^ k := by omega
        let P₁ : Fin d → Prop := fun x ↦ 0 ≤ x.1 ∧ x.1 < 0 + m
        let P₂ : Fin d → Prop := fun x ↦ m ≤ x.1 ∧ x.1 < m + m
        let e₁ := intervalSliceEquiv d 0 m (by omega)
        let e₂ := intervalSliceEquiv d m m (by omega)
        let c₁ : Equiv.Perm (Fin d) := (finRotate m).extendDomain e₁
        let c₂ : Equiv.Perm (Fin d) := (finRotate m).extendDomain e₂
        have hc₁_supp : ∀ x ∈ c₁.support, P₁ x := by
          intro x hx
          rw [Equiv.Perm.support_extend_domain, Finset.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact (e₁ a).2
        have hc₂_supp : ∀ x ∈ c₂.support, P₂ x := by
          intro x hx
          rw [Equiv.Perm.support_extend_domain, Finset.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact (e₂ a).2
        have hdisj : c₁.Disjoint c₂ := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := hc₁_supp x hx₁
          have h2 := hc₂_supp x hx₂
          simp only [P₁, P₂] at h1 h2; omega
        let σ := c₁ * c₂
        have hσ_alt : σ ∈ alternatingGroup (Fin d) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_extendDomain,
            Equiv.Perm.sign_extendDomain, ← pow_two, Int.units_sq]
        let f : Fin d → TreeAut (Fin d) := fun i ↦ if i.1 = 0 ∨ i.1 = m then τ else 1
        have hf_prod : (List.ofFn f).prod = 1 := by
          rw [List.ofFn_eq_map]
          have hmap :
              (List.finRange d).map f =
                (List.finRange d).map
                  (fun i : Fin d ↦ if decide (i.1 = 0 ∨ i.1 = m) then τ else 1) := by
            refine List.map_congr_left fun i _ ↦ ?_
            simp [f]
          rw [hmap, list_prod_ite_pow]
          have hcnt :
              (List.finRange d).countP (fun i : Fin d ↦ decide (i.1 = 0 ∨ i.1 = m)) = 2 := by
            let p₁ : Fin d → Bool := fun i ↦ decide (i.1 = 0)
            let p₂ : Fin d → Bool := fun i ↦ decide (i.1 = m)
            have heq :
                (fun i : Fin d ↦ decide (i.1 = 0 ∨ i.1 = m)) = fun i ↦ p₁ i || p₂ i := by
              funext i; simp [p₁, p₂, Bool.decide_or]
            rw [heq,
              list_countP_or_eq_add p₁ p₂ _ (fun i _ h ↦ by
                simp only [p₁, p₂, decide_eq_true_eq] at h; omega),
              countP_finRange_eq_one (by omega), countP_finRange_eq_one (by omega)]
          rw [hcnt, hτ_sq]
        have hg_mem : wreathPair f σ ∈ verbalSeries d 1 := by
          rw [verbalSeries_one, mem_commutator_wreathPair_iff]
          exact ⟨hf_prod ▸ Subgroup.one_mem _, hσ_alt⟩
        have hσ_pow : σ ^ m = 1 := by
          rw [show σ = c₁ * c₂ from rfl, hdisj.commute.mul_pow,
            intervalCycle_pow_eq_one hm1 (by omega), intervalCycle_pow_eq_one hm1 (by omega),
            one_mul]
        have hgm : (wreathPair f σ) ^ m = h₀ := by
          rw [wreathPair_pow_eq, hσ_pow, wreathPair_eq_iff]
          refine ⟨funext fun i ↦ ?_, rfl⟩
          have hmap :
              (List.range m).map (fun r ↦ f ((σ⁻¹ ^ r) i)) =
                (List.range m).map (fun r ↦
                  if decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m) then τ else 1) := by
            refine List.map_congr_left fun r _ ↦ ?_
            simp [f]
          rw [hmap, list_prod_ite_pow, pow_eq_ite_of_sq_eq_one hτ_sq]
          by_cases hi1 : i.1 < m
          · have hc₂i : c₂ i = i := Equiv.Perm.notMem_support.mp fun hx ↦ by
              have := hc₂_supp i hx; simp only [P₂] at this; omega
            have hiff : ∀ r ∈ List.range m,
                decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m) = decide (r = i.1) := by
              intro r hr
              rw [List.mem_range] at hr
              have : NeZero m := ⟨by omega⟩
              rw [show σ = c₁ * c₂ from rfl, disjoint_perm_inv_pow_apply_left hdisj r hc₂i,
                intervalCycle_inv_pow_of_mem (by omega)
                  (⟨Nat.zero_le _, by omega⟩ : P₁ i) r, Nat.zero_add]
              let a : Fin m := ⟨i.1 - 0, by omega⟩
              have ha_lt : ((a - Fin.ofNat m r : Fin m) : ℕ) < m := (a - Fin.ofNat m r).isLt
              have hne_m : ((a - Fin.ofNat m r : Fin m) : ℕ) ≠ m := by omega
              have hzero : ((a - Fin.ofNat m r : Fin m) : ℕ) = 0 ↔ r = i.1 := by
                rw [show (((a - Fin.ofNat m r : Fin m) : ℕ) = 0) ↔ a - Fin.ofNat m r = 0 from
                    ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
                  sub_eq_zero, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hr]
                simp [a, eq_comm]
              rw [Bool.decide_or, decide_eq_false hne_m, Bool.or_false]
              exact decide_eq_decide.mpr hzero
            rw [List.countP_congr fun r hr ↦ by rw [hiff r hr], countP_range_eq_one hi1]
            have h1mod : (1 : ℕ) % 2 = 1 := rfl
            have hlt : i.1 < 2 ^ k := by omega
            simp [h1mod, hlt]
          · by_cases hi2 : i.1 < 2 ^ k
            · have hc₁i : c₁ i = i := Equiv.Perm.notMem_support.mp fun hx ↦ by
                have := hc₁_supp i hx; simp only [P₁] at this; omega
              have hiff : ∀ r ∈ List.range m,
                  decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m) = decide (r = i.1 - m) := by
                intro r hr
                rw [List.mem_range] at hr
                have : NeZero m := ⟨by omega⟩
                rw [show σ = c₁ * c₂ from rfl, disjoint_perm_inv_pow_apply_right hdisj r hc₁i,
                  intervalCycle_inv_pow_of_mem (by omega)
                    (⟨by omega, by omega⟩ : P₂ i) r]
                let a : Fin m := ⟨i.1 - m, by omega⟩
                have hne_0 : m + ((a - Fin.ofNat m r : Fin m) : ℕ) ≠ 0 := by omega
                have heq_m : m + ((a - Fin.ofNat m r : Fin m) : ℕ) = m ↔ r = i.1 - m := by
                  rw [Nat.add_eq_left,
                    show (((a - Fin.ofNat m r : Fin m) : ℕ) = 0) ↔ a - Fin.ofNat m r = 0 from
                        ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
                    sub_eq_zero, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hr]
                  simp [a, eq_comm]
                rw [Bool.decide_or, decide_eq_false hne_0, Bool.false_or]
                exact decide_eq_decide.mpr heq_m
              rw [List.countP_congr fun r hr ↦ by rw [hiff r hr],
                countP_range_eq_one (by omega : i.1 - m < m)]
              simp [hi2]
            · have hc₁i : c₁ i = i := Equiv.Perm.notMem_support.mp fun hx ↦ by
                have := hc₁_supp i hx; simp only [P₁] at this; omega
              have hc₂i : c₂ i = i := Equiv.Perm.notMem_support.mp fun hx ↦ by
                have := hc₂_supp i hx; simp only [P₂] at this; omega
              have hσi : σ i = i := by simp [σ, hc₁i, hc₂i]
              have hfix : ∀ r : ℕ, (σ⁻¹ ^ r) i = i := fun r ↦ by
                induction r with
                | zero => rfl
                | succ r ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih, (Equiv.Perm.inv_eq_iff_eq).mpr hσi.symm]
              have hzero : (List.range m).countP
                  (fun r ↦ decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m)) = 0 :=
                List.countP_eq_zero.mpr fun r _ ↦ by
                  rw [hfix r]; simp; omega
              rw [hzero]; simp [hi2]
        have he_eq' : ed = m * o := he_eq
        have ho_pow : h₀ ^ o = h₀ := by
          dsimp only [h₀]
          rw [wreathPair_pow_eq, one_pow, wreathPair_eq_iff]
          refine ⟨funext fun i ↦ ?_, rfl⟩
          simp only [inv_one, one_pow, Equiv.Perm.coe_one, id_eq, list_range_map_const_prod]
          by_cases hi : i.1 < 2 ^ k
          · simp only [hi, ite_true, pow_eq_ite_of_sq_eq_one hτ_sq]
            have hmod : o % 2 = 1 := Nat.odd_iff.mp ho
            simp [hmod]
          · simp [hi]
        rw [← ho_pow, ← hgm, ← pow_mul, ← he_eq']
        exact pow_mem_powerSubgroup hg_mem ed
      · have hk_lo' : 2 ^ k < d := hk_lo
        have hd_ge : 2 ^ k + 2 ≤ d := by omega
        obtain ⟨⟨s, hs2, hs_le, hs_eq⟩, o, ho, he_eq⟩ := hcase2 hd_ge
        have h2k_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        have hs_odd : Odd s := by
          by_contra hs_not
          have hs_even : Even s := Nat.not_odd_iff_even.mp hs_not
          have hd_even : Even d := hs_eq ▸ h2k_even.add hs_even
          exact (Nat.not_even_iff_odd.mpr hodd) hd_even
        have hs3 : 3 ≤ s := by
          rcases Nat.eq_or_lt_of_le hs2 with rfl | hgt
          · exact absurd hs_odd (by decide)
          · exact hgt
        let m := 2 ^ k
        have hm_eq : m = 2 ^ Nat.log 2 d := rfl
        have hs_eq' : d = m + s := hs_eq
        have hm2 : 2 ≤ m := by
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        have hm_even : 2 ∣ m := dvd_pow_self 2 (by omega)
        let P₁ : Fin d → Prop := fun x ↦ 0 ≤ x.1 ∧ x.1 < 0 + m
        let e₁ := intervalSliceEquiv d 0 m (by omega)
        let c₁ : Equiv.Perm (Fin d) := (finRotate m).extendDomain e₁
        let x₀ : Fin d := ⟨m, by omega⟩
        let x₁ : Fin d := ⟨m + 1, by omega⟩
        have hx₀₁ : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
        let c₂ : Equiv.Perm (Fin d) := Equiv.swap x₀ x₁
        have hc₁_supp : ∀ x ∈ c₁.support, P₁ x := by
          intro x hx
          rw [Equiv.Perm.support_extend_domain, Finset.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact (e₁ a).2
        have hdisj : c₁.Disjoint c₂ := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := hc₁_supp x hx₁
          rw [Equiv.Perm.support_swap hx₀₁, Finset.mem_insert, Finset.mem_singleton] at hx₂
          simp only [P₁] at h1
          rcases hx₂ with rfl | rfl <;> (dsimp only [x₀, x₁] at h1; omega)
        let σ := c₁ * c₂
        have hc₁_sign : c₁.sign = -1 := by
          rw [Equiv.Perm.sign_extendDomain, sign_finRotate_of_even (by omega) hm_even]
        have hc₂_sign : c₂.sign = -1 := Equiv.Perm.sign_swap hx₀₁
        have hσ_alt : σ ∈ alternatingGroup (Fin d) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hc₁_sign, hc₂_sign]; rfl
        let f : Fin d → TreeAut (Fin d) :=
          fun i ↦ if i.1 = 0 ∨ i.1 = m ∨ i.1 = m + 1 ∨ i.1 = d - 1 then τ else 1
        have hf_prod : (List.ofFn f).prod = 1 := by
          rw [List.ofFn_eq_map]
          have hmap :
              (List.finRange d).map f =
                (List.finRange d).map (fun i : Fin d ↦
                  if decide (i.1 = 0 ∨ i.1 = m ∨ i.1 = m + 1 ∨ i.1 = d - 1) then τ else 1) := by
            refine List.map_congr_left fun i _ ↦ ?_
            simp [f]
          rw [hmap, list_prod_ite_pow]
          have h0m : m + 1 < d - 1 := by omega
          have hcnt :
              (List.finRange d).countP
                  (fun i : Fin d ↦ decide (i.1 = 0 ∨ i.1 = m ∨ i.1 = m + 1 ∨ i.1 = d - 1)) = 4 := by
            let p₁ : Fin d → Bool := fun i ↦ decide (i.1 = 0)
            let p₂ : Fin d → Bool := fun i ↦ decide (i.1 = m)
            let p₃ : Fin d → Bool := fun i ↦ decide (i.1 = m + 1)
            let p₄ : Fin d → Bool := fun i ↦ decide (i.1 = d - 1)
            have heq :
                (fun i : Fin d ↦ decide (i.1 = 0 ∨ i.1 = m ∨ i.1 = m + 1 ∨ i.1 = d - 1)) =
                  fun i ↦ p₁ i || (p₂ i || (p₃ i || p₄ i)) := by
              funext i; simp [p₁, p₂, p₃, p₄, Bool.decide_or]
            rw [heq,
              list_countP_or_eq_add p₁ _ _ (fun i _ h ↦ by
                simp only [p₁, p₂, p₃, p₄, Bool.or_eq_true, decide_eq_true_eq] at h; omega),
              list_countP_or_eq_add p₂ _ _ (fun i _ h ↦ by
                simp only [p₂, p₃, p₄, Bool.or_eq_true, decide_eq_true_eq] at h; omega),
              list_countP_or_eq_add p₃ p₄ _ (fun i _ h ↦ by
                simp only [p₃, p₄, decide_eq_true_eq] at h; omega),
              countP_finRange_eq_one (by omega), countP_finRange_eq_one (by omega),
              countP_finRange_eq_one (by omega), countP_finRange_eq_one (by omega)]
          rw [hcnt, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hτ_sq, one_pow]
        have hg_mem : wreathPair f σ ∈ verbalSeries d 1 := by
          rw [verbalSeries_one, mem_commutator_wreathPair_iff]
          exact ⟨hf_prod ▸ Subgroup.one_mem _, hσ_alt⟩
        have hc₂_pow : c₂ ^ m = 1 := by
          obtain ⟨t, ht⟩ := hm_even
          rw [ht, pow_mul, show c₂ ^ 2 = 1 from by simp [c₂, pow_two], one_pow]
        have hσ_pow : σ ^ m = 1 := by
          rw [show σ = c₁ * c₂ from rfl, hdisj.commute.mul_pow,
            intervalCycle_pow_eq_one (by omega) (by omega), hc₂_pow, one_mul]
        have hgm : (wreathPair f σ) ^ m = h₀ := by
          rw [wreathPair_pow_eq, hσ_pow, wreathPair_eq_iff]
          refine ⟨funext fun i ↦ ?_, rfl⟩
          have hmap :
              (List.range m).map (fun r ↦ f ((σ⁻¹ ^ r) i)) =
                (List.range m).map (fun r ↦
                  if decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m ∨
                    ((σ⁻¹ ^ r) i).1 = m + 1 ∨ ((σ⁻¹ ^ r) i).1 = d - 1) then τ else 1) := by
            refine List.map_congr_left fun r _ ↦ ?_
            simp [f]
          rw [hmap, list_prod_ite_pow, pow_eq_ite_of_sq_eq_one hτ_sq]
          by_cases hi1 : i.1 < m
          · have hc₂i : c₂ i = i := Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by have hv := congrArg Fin.val h; simp only [x₀] at hv; omega)
              (fun h ↦ by have hv := congrArg Fin.val h; simp only [x₁] at hv; omega)
            have hiff : ∀ r ∈ List.range m,
                decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m ∨
                  ((σ⁻¹ ^ r) i).1 = m + 1 ∨ ((σ⁻¹ ^ r) i).1 = d - 1) = decide (r = i.1) := by
              intro r hr
              rw [List.mem_range] at hr
              have : NeZero m := ⟨by omega⟩
              rw [show σ = c₁ * c₂ from rfl, disjoint_perm_inv_pow_apply_left hdisj r hc₂i,
                intervalCycle_inv_pow_of_mem (by omega)
                  (⟨Nat.zero_le _, by omega⟩ : P₁ i) r, Nat.zero_add]
              let a : Fin m := ⟨i.1 - 0, by omega⟩
              have ha_lt : ((a - Fin.ofNat m r : Fin m) : ℕ) < m := (a - Fin.ofNat m r).isLt
              have hzero : ((a - Fin.ofNat m r : Fin m) : ℕ) = 0 ↔ r = i.1 := by
                rw [show (((a - Fin.ofNat m r : Fin m) : ℕ) = 0) ↔ a - Fin.ofNat m r = 0 from
                    ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩,
                  sub_eq_zero, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hr]
                simp [a, eq_comm]
              have hne1 : ((a - Fin.ofNat m r : Fin m) : ℕ) ≠ m := by omega
              have hne2 : ((a - Fin.ofNat m r : Fin m) : ℕ) ≠ m + 1 := by omega
              have hne3 : ((a - Fin.ofNat m r : Fin m) : ℕ) ≠ d - 1 := by omega
              rw [Bool.decide_or, Bool.decide_or, Bool.decide_or, decide_eq_false hne1,
                decide_eq_false hne2, decide_eq_false hne3, Bool.or_false, Bool.or_false,
                Bool.or_false]
              exact decide_eq_decide.mpr hzero
            rw [List.countP_congr fun r hr ↦ by rw [hiff r hr], countP_range_eq_one hi1]
            have h1mod : (1 : ℕ) % 2 = 1 := rfl
            have hlt : i.1 < 2 ^ k := hi1
            simp [h1mod, hlt]
          · have hc₁i : c₁ i = i := Equiv.Perm.notMem_support.mp fun hx ↦ by
              have := hc₁_supp i hx; simp only [P₁] at this; omega
            by_cases hi2 : i.1 = m ∨ i.1 = m + 1
            · have hall : ∀ r ∈ List.range m,
                  decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m ∨
                    ((σ⁻¹ ^ r) i).1 = m + 1 ∨ ((σ⁻¹ ^ r) i).1 = d - 1) = true := by
                intro r _
                rw [show σ = c₁ * c₂ from rfl, disjoint_perm_inv_pow_apply_right hdisj r hc₁i]
                have hpow_c2 : ∀ n : ℕ, (c₂⁻¹ ^ n) i = x₀ ∨ (c₂⁻¹ ^ n) i = x₁ := by
                  intro n
                  induction n with
                  | zero =>
                    rcases hi2 with h | h
                    · left; exact Fin.ext h
                    · right; exact Fin.ext h
                  | succ n ih =>
                    rw [pow_succ', Equiv.Perm.mul_apply]
                    have hc₂inv : ∀ z : Fin d, c₂⁻¹ z = c₂ z := fun z ↦
                      congrFun (congrArg DFunLike.coe (Equiv.swap_inv x₀ x₁)) z
                    rw [hc₂inv]
                    rcases ih with h | h <;> rw [h]
                    · right; simp [c₂]
                    · left; simp [c₂]
                rcases hpow_c2 r with h | h
                · rw [h]; simp [x₀]
                · rw [h]; simp [x₁]
              have hcnt_m :
                  (List.range m).countP (fun r ↦ decide (((σ⁻¹ ^ r) i).1 = 0 ∨
                    ((σ⁻¹ ^ r) i).1 = m ∨ ((σ⁻¹ ^ r) i).1 = m + 1 ∨
                    ((σ⁻¹ ^ r) i).1 = d - 1)) = m := by
                rw [List.countP_eq_length.mpr hall, List.length_range]
              rw [hcnt_m]
              have hmod0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hm_even
              simp [hmod0, show ¬ i.1 < 2 ^ k from hi1]
            · have hc₂i : c₂ i = i := Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ hi2 (Or.inl (by simp [h, x₀])))
                (fun h ↦ hi2 (Or.inr (by simp [h, x₁])))
              have hσi : σ i = i := by simp [σ, hc₁i, hc₂i]
              have hfix : ∀ r : ℕ, (σ⁻¹ ^ r) i = i := fun r ↦ by
                induction r with
                | zero => rfl
                | succ r ih =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ih, (Equiv.Perm.inv_eq_iff_eq).mpr hσi.symm]
              by_cases hid : i.1 = d - 1
              · have hall : ∀ r ∈ List.range m,
                    decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m ∨
                      ((σ⁻¹ ^ r) i).1 = m + 1 ∨ ((σ⁻¹ ^ r) i).1 = d - 1) = true := by
                  intro r _; rw [hfix r]; simp [hid]
                have hcnt_m :
                    (List.range m).countP (fun r ↦ decide (((σ⁻¹ ^ r) i).1 = 0 ∨
                      ((σ⁻¹ ^ r) i).1 = m ∨ ((σ⁻¹ ^ r) i).1 = m + 1 ∨
                      ((σ⁻¹ ^ r) i).1 = d - 1)) = m := by
                  rw [List.countP_eq_length.mpr hall, List.length_range]
                rw [hcnt_m]
                have hmod0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hm_even
                simp [hmod0, show ¬ i.1 < 2 ^ k from hi1]
              · have hzero : (List.range m).countP
                    (fun r ↦ decide (((σ⁻¹ ^ r) i).1 = 0 ∨ ((σ⁻¹ ^ r) i).1 = m ∨
                      ((σ⁻¹ ^ r) i).1 = m + 1 ∨ ((σ⁻¹ ^ r) i).1 = d - 1)) = 0 :=
                  List.countP_eq_zero.mpr fun r _ ↦ by
                    rw [hfix r]; simp; omega
                rw [hzero]; simp [show ¬ i.1 < 2 ^ k from hi1]
        have he_eq' : ed = m * o := he_eq
        have ho_pow : h₀ ^ o = h₀ := by
          dsimp only [h₀]
          rw [wreathPair_pow_eq, one_pow, wreathPair_eq_iff]
          refine ⟨funext fun i ↦ ?_, rfl⟩
          simp only [inv_one, one_pow, Equiv.Perm.coe_one, id_eq, list_range_map_const_prod]
          by_cases hi : i.1 < 2 ^ k
          · simp only [hi, ite_true, pow_eq_ite_of_sq_eq_one hτ_sq]
            have hmod : o % 2 = 1 := Nat.odd_iff.mp ho
            simp [hmod]
          · simp [hi]
        rw [← ho_pow, ← hgm, ← pow_mul, ← he_eq']
        exact pow_mem_powerSubgroup hg_mem ed
    have hpow2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    let j₂ : Fin d := ⟨2 ^ k, hk_lo⟩
    have hj₂0 : j₂.1 ≠ 0 := by dsimp [j₂]; omega
    have hj₂1 : j₂.1 ≠ 1 := by dsimp [j₂]; omega
    have hij1 : i₁ ≠ j₂ := by simp [i₁, j₂, Fin.ext_iff]; omega
    have hij0 : i₀ ≠ j₂ := by simp [i₀, j₂, Fin.ext_iff]; omega
    let h₁ := paperConj h₀ (rootedPermHom (Equiv.swap i₁ j₂))
    let h₂ := paperConj h₀ (rootedPermHom (Equiv.swap i₀ j₂))
    have hh₁_mem : h₁ ∈ powerSubgroup (verbalSeries d 1) ed := by
      simpa [h₁, paperConj_def] using
        (instNormalPowerSubgroup (verbalSeries d 1) ed).conj_mem _ hh₀_mem
          (rootedPermHom (Equiv.swap i₁ j₂))⁻¹
    have hh₂_mem : h₂ ∈ powerSubgroup (verbalSeries d 1) ed := by
      simpa [h₂, paperConj_def] using
        (instNormalPowerSubgroup (verbalSeries d 1) ed).conj_mem _ hh₀_mem
          (rootedPermHom (Equiv.swap i₀ j₂))⁻¹
    have hpair_eq : h₁ * h₂ =
        wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then τ else 1) 1 := by
      dsimp only [h₁, h₂, h₀]
      rw [wreathPair_conj_rootedPermHom, wreathPair_conj_rootedPermHom]
      simp only [mul_one, inv_mul_cancel, wreathPair_mul, inv_one, Equiv.Perm.coe_one, id_eq]
      rw [wreathPair_eq_iff]
      refine ⟨funext fun i ↦ ?_, rfl⟩
      by_cases hi0 : i.1 = 0
      · have hi : i = i₀ := Fin.ext hi0
        rw [hi, Equiv.swap_apply_of_ne_of_ne hi₀₁ hij0, Equiv.swap_apply_left]
        simp [i₀, j₂, show 0 < 2 ^ k by positivity]
      · by_cases hi1 : i.1 = 1
        · have hi : i = i₁ := Fin.ext hi1
          rw [hi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi₀₁.symm hij1]
          simp [i₁, j₂, show 1 < 2 ^ k by omega]
        · by_cases hij : i = j₂
          · rw [hij, Equiv.swap_apply_right, Equiv.swap_apply_right]
            simp [i₀, i₁, show 0 < 2 ^ k by omega, show 1 < 2 ^ k by omega,
              hj₂0, hj₂1, ← pow_two, hτ_sq]
          · have hni0 : i ≠ i₀ := fun h ↦ hi0 (congrArg Fin.val h)
            have hni1 : i ≠ i₁ := fun h ↦ hi1 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hni1 hij, Equiv.swap_apply_of_ne_of_ne hni0 hij]
            by_cases hlt : i.1 < 2 ^ k
            · simp [hlt, hi0, hi1, ← pow_two, hτ_sq]
            · simp [hlt, hi0, hi1]
    have hpair_mem :
        wreathPair (fun i : Fin d ↦ if i.1 = 0 ∨ i.1 = 1 then τ else 1) 1 ∈
          powerSubgroup (verbalSeries d 1) ed :=
      hpair_eq ▸ Subgroup.mul_mem _ hh₁_mem hh₂_mem
    have hfi : IsFullyInvariant (powerSubgroup (verbalSeries d 1) ed) :=
      isFullyInvariant_powerSubgroup (by rw [verbalSeries_one]; exact isFullyInvariant_commutator _)
        ed
    rw [verbalSeries_two]
    exact (commutator_inf_st1_le_endomorphicClosure_pair hd hτ_not).trans
      (endomorphicClosure_le_of_isFullyInvariant hfi hpair_mem)

end Lemmas16And17

end Papers.arxiv_2402_08501
