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

public import Papers.arxiv_2402_08501.EndomorphicClosure
import Papers.arxiv_2402_08501.PermPrelims

/-!
# The Verbal Subgroup Series `M_k` and Proposition 15

This module formalizes the descending subgroup series `M_k` and Proposition 15 (`clauseI`) from
Section 4 (lines 581–626) of Delizia, Garciarena, and Noce (*On verbal subgroups of the group of
automorphisms of regular rooted trees*, `arXiv:2402.08501`):

1. **The descending series `verbalSeries d k` ($M_k$)**:
   $M_0 = \mathrm{Aut}\,\mathcal{T}$, $M_1 = (\mathrm{Aut}\,\mathcal{T})'$,
   $M_2 = (\mathrm{Aut}\,\mathcal{T})' \cap \mathrm{St}(1)$, and
   $M_{k+2} = M_k \times \dots \times M_k$ for $k \ge 1$; normality, antitone/strictly descending
   behavior for $d \ge 3$, level-$k$ section characterizations,
   $M_{2k+2} = M_{2k+1} \cap \mathrm{St}(k+1)$, and trivial intersection $\bigcap_k M_k = \{1\}$.
2. **Proposition 15 (`clauseI`)**:
   for odd $d \ge 3$ and $g \in M_k \setminus M_{k+1}$, $M_k \le \langle\langle g \rangle\rangle$.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08501.verbalSeries`
- `Papers.arxiv_2402_08501.instNormalVerbalSeries`
- `Papers.arxiv_2402_08501.antitone_verbalSeries`
- `Papers.arxiv_2402_08501.strictAnti_verbalSeries`
- `Papers.arxiv_2402_08501.mem_verbalSeries_two_mul_add_one_iff`
- `Papers.arxiv_2402_08501.mem_verbalSeries_two_mul_add_two_iff`
- `Papers.arxiv_2402_08501.verbalSeries_two_mul_add_two_eq_inf`
- `Papers.arxiv_2402_08501.iInf_verbalSeries_eq_bot`
- `Papers.arxiv_2402_08501.verbalSeries_le_endomorphicClosure_of_mem_sdiff`

## Source correspondence

- `survey.tex`, Section 4 (Verbal subgroups, lines 581–626):
  inductive definition of $M_k$, level characterizations, trivial intersection, and
  Proposition 15.

## Formalization notes

- Full invariance of $M_k$ (`survey.tex` line 601): stated as an immediate consequence of
  Lemmas 12 and 14, which only classify endomorphic closures on $M_0 \setminus M_1$ and
  $M_1 \setminus M_2$ (excluding $d = 2, 4$) and do not establish full invariance for $k \ge 2$.
  `VerbalSubgroups.lean` proves `isFullyInvariant_verbalSeries` for odd $d \ge 3$ inductively
  from Lemma 19 and `isFullyInvariant_powerSubgroup`.
- Proposition 15 (`survey.tex` lines 603, 608–616): the statement writes $g = (g_1, \dots,
  g_{d^k}) \in M_k \setminus M_{k+1}$ uniformly across all $k$, even though for $k = 1$ the
  element $g$ need not lie in $\mathrm{St}(1)$. Moreover, for $M_{2k} \setminus M_{2k+1}$
  ($k \ge 2$), lines 608–616 treat level-$k$ blocks as a flat $d^k$-tuple with $g_1 \cdots
  g_{d^k} \in \ker P$ and invoke level-$1$ Lemma 13 to deduce $M_{2k}$, also writing
  $((\mathrm{Aut}\,\mathcal{T})' \times \stackrel{d^{k-1}}{\dots} \times
  (\mathrm{Aut}\,\mathcal{T})') \cap \mathrm{St}(k)$. Here
  `verbalSeries_le_endomorphicClosure_of_mem_sdiff` proves Proposition 15 by strong induction on
  $k$ via `branchingProduct_endomorphicClosure_le_of_single`.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. The Descending Series `M_k` and Level Characterizations -/

section VerbalSeriesDefinition

/-- The descending subgroup series $M_k \le \mathrm{Aut}\,\mathcal{T}_d$ defined in Section 4:
$M_0 = \mathrm{Aut}\,\mathcal{T}_d$, $M_1 = (\mathrm{Aut}\,\mathcal{T}_d)'$,
$M_2 = (\mathrm{Aut}\,\mathcal{T}_d)' \cap \mathrm{St}(1)$, and
$M_{k+2} = M_k \times \dots \times M_k$ for $k \ge 1$. -/
def verbalSeries (d : ℕ) : ℕ → Subgroup (TreeAut (Fin d))
  | 0 => ⊤
  | 1 => commutator (TreeAut (Fin d))
  | 2 => commutator (TreeAut (Fin d)) ⊓ TreeAut.levelStabilizer ⊤ 1
  | k + 3 => TreeAut.branchingProduct (verbalSeries d (k + 1))

/-- Base value $M_0 = \mathrm{Aut}\,\mathcal{T}_d$. -/
@[simp]
theorem verbalSeries_zero (d : ℕ) : verbalSeries d 0 = ⊤ := by rfl

/-- Base value $M_1 = (\mathrm{Aut}\,\mathcal{T}_d)'$. -/
@[simp]
theorem verbalSeries_one (d : ℕ) : verbalSeries d 1 = commutator (TreeAut (Fin d)) := by rfl

/-- Base value $M_2 = (\mathrm{Aut}\,\mathcal{T}_d)' \cap \mathrm{St}(1)$. -/
@[simp]
theorem verbalSeries_two (d : ℕ) :
    verbalSeries d 2 = commutator (TreeAut (Fin d)) ⊓ TreeAut.levelStabilizer ⊤ 1 := by rfl

/-- Inductive step $M_{k+2} = \psi_1^{-1}(M_k^d)$ for $1 \le k$. -/
theorem verbalSeries_add_two (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    verbalSeries d (k + 2) = TreeAut.branchingProduct (verbalSeries d k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma normal_branchingProduct_of_normal {d : ℕ} (K : Subgroup (TreeAut (Fin d)))
    [K.Normal] : (TreeAut.branchingProduct K).Normal := by
  refine ⟨fun g hg y ↦ ?_⟩
  obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
  obtain ⟨x, τ, rfl⟩ : ∃ x τ, wreathPair x τ = y := ⟨_, _, wreathPair_firstLevelPerm_inv y⟩
  rw [mem_branchingProduct_iff_wreathPair] at hg
  obtain ⟨rfl, hf⟩ := hg
  have hconj : wreathPair x τ * wreathPair f 1 * (wreathPair x τ)⁻¹ =
      wreathPair (fun i ↦ x i * f (τ⁻¹ i) * (x i)⁻¹) 1 := by
    rw [wreathPair_mul, wreathPair_inv, wreathPair_mul, mul_one, mul_inv_cancel]
    refine congrArg (wreathPair · 1) (funext fun i ↦ ?_)
    simp
  rw [hconj, mem_branchingProduct_iff_wreathPair]
  refine ⟨rfl, fun i ↦ ?_⟩
  exact (inferInstance : K.Normal).conj_mem (f (τ⁻¹ i)) (hf (τ⁻¹ i)) (x i)

/-- Every subgroup `verbalSeries d k` is normal in `TreeAut (Fin d)`. -/
instance instNormalVerbalSeries (d k : ℕ) : (verbalSeries d k).Normal := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [verbalSeries_zero]; infer_instance
    | 1 => rw [verbalSeries_one]; infer_instance
    | 2 => rw [verbalSeries_two]; infer_instance
    | k + 3 =>
      rw [verbalSeries_add_two d (by omega)]
      have := ih (k + 1) (by omega)
      exact normal_branchingProduct_of_normal (verbalSeries d (k + 1))

private lemma branchingProduct_mono {X : Type*} {K₁ K₂ : Subgroup (TreeAut X)}
    (h : K₁ ≤ K₂) : TreeAut.branchingProduct K₁ ≤ TreeAut.branchingProduct K₂ := by
  intro g hg
  rw [TreeAut.mem_branchingProduct_iff] at hg ⊢
  exact ⟨hg.1, fun x ↦ h (hg.2 x)⟩

/-- $M_3 \le M_2$. -/
theorem verbalSeries_three_le_two (d : ℕ) : verbalSeries d 3 ≤ verbalSeries d 2 := by
  rw [verbalSeries_add_two d (by decide : 1 ≤ 1), verbalSeries_one, verbalSeries_two]
  intro g hg
  obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
  rw [mem_branchingProduct_iff_wreathPair] at hg
  obtain ⟨rfl, hf⟩ := hg
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_commutator_wreathPair_iff]
    refine ⟨Subgroup.list_prod_mem _ fun y hy ↦ ?_, Subgroup.one_mem _⟩
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    exact hf i
  · exact (TreeAut.mem_levelStabilizer_one_iff).mpr
      ⟨Subgroup.mem_top _, firstLevelPerm_wreathPair f 1⟩

/-- `verbalSeries d (k + 1) ≤ verbalSeries d k` for all `d` and `k`. -/
theorem verbalSeries_succ_le (d k : ℕ) : verbalSeries d (k + 1) ≤ verbalSeries d k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact le_top
    | 1 => exact inf_le_left
    | 2 => exact verbalSeries_three_le_two d
    | k + 3 =>
      conv_lhs => rw [show k + 3 + 1 = (k + 2) + 2 from rfl, verbalSeries_add_two d (by omega)]
      conv_rhs => rw [show k + 3 = (k + 1) + 2 from rfl, verbalSeries_add_two d (by omega)]
      exact branchingProduct_mono (ih (k + 1) (by omega))

/-- The series `verbalSeries d` is antitone: $m \le n \implies M_n \le M_m$. -/
theorem antitone_verbalSeries (d : ℕ) : Antitone (verbalSeries d) :=
  antitone_nat_of_succ_le (verbalSeries_succ_le d)

/-- For $3 \le d$, `verbalSeries d` is strictly descending: $M_0 > M_1 > M_2 > \dots$. -/
theorem strictAnti_verbalSeries {d : ℕ} (hd : 3 ≤ d) : StrictAnti (verbalSeries d) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  refine lt_of_le_of_ne (verbalSeries_succ_le d k) ?_
  suffices hex : ∀ m : ℕ, ∃ g : TreeAut (Fin d),
      g ∈ verbalSeries d m ∧ g ∉ verbalSeries d (m + 1) by
    intro heq
    obtain ⟨g, hg1, hg2⟩ := hex k
    exact hg2 (heq ▸ hg1)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      let τ : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁
      refine ⟨rootedPermHom τ, Subgroup.mem_top _, fun hmem ↦ ?_⟩
      rw [verbalSeries_one, rootedPermHom_apply, mem_commutator_wreathPair_iff] at hmem
      have hsign : τ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem.2
      rw [Equiv.Perm.sign_swap hi₀₁] at hsign
      exact absurd hsign (by decide)
    | 1 =>
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      let i₂ : Fin d := ⟨2, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
      have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
      let c : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
      have hc_alt : c ∈ alternatingGroup (Fin d) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hi₀₁,
          Equiv.Perm.sign_swap hi₁₂]
        rfl
      refine ⟨rootedPermHom c, ?_, fun hmem ↦ ?_⟩
      · rw [verbalSeries_one, rootedPermHom_apply, mem_commutator_wreathPair_iff]
        refine ⟨?_, hc_alt⟩
        have h1 : (List.ofFn (1 : Fin d → TreeAut (Fin d))).prod = 1 :=
          List.prod_eq_one fun _ hx ↦ by
            rw [List.mem_ofFn] at hx; obtain ⟨_, rfl⟩ := hx; rfl
        rw [h1]; exact Subgroup.one_mem _
      · rw [verbalSeries_two, Subgroup.mem_inf, TreeAut.mem_levelStabilizer_one_iff,
          firstLevelPerm_rootedPermHom] at hmem
        have hc0 : c i₀ = i₁ := by
          simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi₀₁ hi₀₂]
        have heq := DFunLike.congr_fun hmem.2.2 i₀
        rw [hc0, Equiv.Perm.one_apply] at heq
        have hv : i₁.1 = i₀.1 := congrArg Fin.val heq
        simp only [i₀, i₁] at hv
        omega
    | m + 2 =>
      obtain ⟨h, hh1, hh2⟩ := ih m (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        let i₀ : Fin d := ⟨0, by omega⟩
        let i₁ : Fin d := ⟨1, by omega⟩
        have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        let s : TreeAut (Fin d) := rootedPermHom (Equiv.swap i₀ i₁)
        refine ⟨wreathPair (fun j : Fin d ↦ if j.1 = 0 then s else if j.1 = 1 then s else 1) 1,
          ?_, fun hmem ↦ ?_⟩
        · rw [verbalSeries_two, Subgroup.mem_inf]
          refine ⟨?_, (TreeAut.mem_levelStabilizer_one_iff).mpr
            ⟨Subgroup.mem_top _, firstLevelPerm_wreathPair _ 1⟩⟩
          rw [mem_commutator_wreathPair_iff]
          refine ⟨?_, Subgroup.one_mem _⟩
          have hsq : s * s = 1 := by
            dsimp [s]; rw [← map_mul, Equiv.swap_mul_self, map_one]
          let f : Fin d → TreeAut (Fin d) :=
            fun j ↦ if j.1 = 0 then s else if j.1 = 1 then s else 1
          have hprod : (List.ofFn f).prod = 1 := by
            obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ d)
            rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
            have htail : (List.ofFn (fun j : Fin (m' + 1) ↦ f j.succ.succ)).prod = 1 :=
              List.prod_eq_one fun x hx ↦ by
                rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; dsimp [f]
            rw [htail, mul_one, show f 0 = s from rfl, show f (0 : Fin (m' + 2)).succ = s from rfl,
              hsq]
          change (List.ofFn f).prod ∈ commutator (TreeAut (Fin d))
          rw [hprod]; exact Subgroup.one_mem _
        · rw [verbalSeries_add_two d (by decide : 1 ≤ 1),
            mem_branchingProduct_iff_wreathPair] at hmem
          have hs_mem := hmem.2 i₀
          simp only [i₀, ↓reduceIte, verbalSeries_one] at hs_mem
          have hfalse : s ∈ commutator (TreeAut (Fin d)) := hs_mem
          rw [show s = rootedPermHom (Equiv.swap i₀ i₁) from rfl, rootedPermHom_apply,
            mem_commutator_wreathPair_iff] at hfalse
          have hsign : (Equiv.swap i₀ i₁).sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hfalse.2
          rw [Equiv.Perm.sign_swap hi₀₁] at hsign
          exact absurd hsign (by decide)
      · have hm1 : 1 ≤ m := by omega
        let i₀ : Fin d := ⟨0, by omega⟩
        refine ⟨wreathPair (fun j : Fin d ↦ if j = i₀ then h else 1) 1, ?_, fun hmem ↦ ?_⟩
        · rw [verbalSeries_add_two d hm1, mem_branchingProduct_iff_wreathPair]
          refine ⟨rfl, fun j ↦ ?_⟩
          split_ifs
          · exact hh1
          · exact (verbalSeries d m).one_mem
        · rw [verbalSeries_add_two d (by omega : 1 ≤ m + 1),
            mem_branchingProduct_iff_wreathPair] at hmem
          have hj := hmem.2 i₀
          simp only [↓reduceIte] at hj
          exact hh2 hj

private lemma mem_verbalSeries_iter_iff (d : ℕ) (K : Subgroup (TreeAut (Fin d))) :
    ∀ k : ℕ, ∀ g : TreeAut (Fin d),
      g ∈ (Nat.iterate TreeAut.branchingProduct k K) ↔
        g ∈ TreeAut.levelStabilizer ⊤ k ∧
          ∀ u : List.Vector (Fin d) k, g.restrict u.1 ∈ K := by
  intro k
  induction k with
  | zero =>
    intro g
    simp only [Function.iterate_zero, id_eq, TreeAut.levelStabilizer_zero, Subgroup.mem_top,
      true_and]
    constructor
    · intro hg u
      have hu : u.1 = [] := List.length_eq_zero_iff.mp u.2
      rwa [hu, TreeAut.restrict_nil]
    · intro h
      have h0 : g.restrict [] ∈ K := h List.Vector.nil
      simpa [TreeAut.restrict_nil] using h0
  | succ k ih =>
    intro g
    rw [Function.iterate_succ_apply']
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
    rw [mem_branchingProduct_iff_wreathPair]
    constructor
    · rintro ⟨rfl, hf⟩
      have h1 : wreathPair f 1 ∈ TreeAut.levelStabilizer ⊤ 1 :=
        (TreeAut.mem_levelStabilizer_one_iff).mpr
          ⟨Subgroup.mem_top _, firstLevelPerm_wreathPair f 1⟩
      have hsec : ∀ x : List.Vector (Fin d) 1,
          (wreathPair f 1).restrict x.1 ∈ TreeAut.levelStabilizer ⊤ k ∧
            ∀ u : List.Vector (Fin d) k,
              ((wreathPair f 1).restrict x.1).restrict u.1 ∈ K := by
        intro x
        obtain ⟨a, ha⟩ : ∃ a : Fin d, x.1 = [a] := by
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp x.2
          exact ⟨a, ha⟩
        rw [ha, TreeAut.restrict_singleton, restrictLetter_wreathPair, Equiv.Perm.one_apply]
        exact (ih (f a)).mp (hf a)
      have hstab : wreathPair f 1 ∈ TreeAut.levelStabilizer ⊤ (k + 1) := by
        rw [add_comm, TreeAut.mem_levelStabilizer_top_add_iff]
        exact ⟨h1, fun x ↦ (hsec x).1⟩
      refine ⟨hstab, fun u ↦ ?_⟩
      obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons u
      have hres := (hsec (List.Vector.singletonEquiv a)).2 v
      change ((wreathPair f 1).restrict [a]).restrict v.1 ∈ K at hres
      change (wreathPair f 1).restrict (a :: v.1) ∈ K
      simpa [TreeAut.restrict_cons] using hres
    · rintro ⟨hstab, hu⟩
      rw [add_comm, TreeAut.mem_levelStabilizer_top_add_iff] at hstab
      have hσ : σ = 1 := by
        simpa using (TreeAut.mem_levelStabilizer_one_iff.mp hstab.1).2
      subst hσ
      refine ⟨rfl, fun a ↦ (ih _).mpr ⟨?_, fun v ↦ ?_⟩⟩
      · have hxa := hstab.2 (List.Vector.singletonEquiv a)
        change (wreathPair f 1).restrict [a] ∈ TreeAut.levelStabilizer ⊤ k at hxa
        simpa [TreeAut.restrict_singleton] using hxa
      · have hcons := hu (a ::ᵥ v)
        change (wreathPair f 1).restrict (a :: v.1) ∈ K at hcons
        simpa [TreeAut.restrict_cons] using hcons

/-- Iterative representation $M_{2k+1} = \mathrm{branchingProduct}^k(M_1)$. -/
theorem verbalSeries_two_mul_add_one_eq_iter (d k : ℕ) :
    verbalSeries d (2 * k + 1) = Nat.iterate TreeAut.branchingProduct k (verbalSeries d 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      verbalSeries_add_two d (by omega : 1 ≤ 2 * k + 1), ih, Function.iterate_succ_apply']

/-- Iterative representation $M_{2k+2} = \mathrm{branchingProduct}^k(M_2)$. -/
theorem verbalSeries_two_mul_add_two_eq_iter (d k : ℕ) :
    verbalSeries d (2 * k + 2) = Nat.iterate TreeAut.branchingProduct k (verbalSeries d 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
      verbalSeries_add_two d (by omega : 1 ≤ 2 * k + 2), ih, Function.iterate_succ_apply']

/-- Level-$k$ characterization of $M_{2k+1}$: $g \in M_{2k+1} \iff g \in \mathrm{St}(k)$ and
$\forall u \in X^k,\; g|_u \in (\mathrm{Aut}\,\mathcal{T}_d)'$. -/
theorem mem_verbalSeries_two_mul_add_one_iff {d k : ℕ} {g : TreeAut (Fin d)} :
    g ∈ verbalSeries d (2 * k + 1) ↔
      g ∈ TreeAut.levelStabilizer ⊤ k ∧
        ∀ u : List.Vector (Fin d) k, g.restrict u.1 ∈ commutator (TreeAut (Fin d)) := by
  rw [verbalSeries_two_mul_add_one_eq_iter]
  exact mem_verbalSeries_iter_iff d (verbalSeries d 1) k g

/-- $M_{2k+1} \le \mathrm{St}(k)$. -/
theorem verbalSeries_two_mul_add_one_le_levelStabilizer (d k : ℕ) :
    verbalSeries d (2 * k + 1) ≤ TreeAut.levelStabilizer ⊤ k :=
  fun _ hg ↦ (mem_verbalSeries_two_mul_add_one_iff.mp hg).1

/-- Level-$k$ characterization of $M_{2k+2}$:
$g \in M_{2k+2} \iff g \in \mathrm{St}(k) \land \forall u \in X^k,\; g|_u \in M_2$. -/
theorem mem_verbalSeries_two_mul_add_two_iff {d k : ℕ} {g : TreeAut (Fin d)} :
    g ∈ verbalSeries d (2 * k + 2) ↔
      g ∈ TreeAut.levelStabilizer ⊤ k ∧
        ∀ u : List.Vector (Fin d) k, g.restrict u.1 ∈ verbalSeries d 2 := by
  rw [verbalSeries_two_mul_add_two_eq_iter]
  exact mem_verbalSeries_iter_iff d (verbalSeries d 2) k g

/-- $M_{2k+2} = M_{2k+1} \cap \mathrm{St}(k + 1)$. -/
theorem verbalSeries_two_mul_add_two_eq_inf (d k : ℕ) :
    verbalSeries d (2 * k + 2) =
      verbalSeries d (2 * k + 1) ⊓ TreeAut.levelStabilizer ⊤ (k + 1) := by
  ext g
  rw [mem_verbalSeries_two_mul_add_two_iff, Subgroup.mem_inf, mem_verbalSeries_two_mul_add_one_iff,
    TreeAut.mem_levelStabilizer_top_add_iff]
  constructor
  · rintro ⟨hk, hu⟩
    refine ⟨⟨hk, fun u ↦ (Subgroup.mem_inf.mp (hu u)).1⟩, hk,
      fun u ↦ (Subgroup.mem_inf.mp (hu u)).2⟩
  · rintro ⟨⟨hk, hu1⟩, _, hu2⟩
    exact ⟨hk, fun u ↦ Subgroup.mem_inf.mpr ⟨hu1 u, hu2 u⟩⟩

/-- $M_{2k+2} \le \mathrm{St}(k + 1)$. -/
theorem verbalSeries_two_mul_add_two_le_levelStabilizer (d k : ℕ) :
    verbalSeries d (2 * k + 2) ≤ TreeAut.levelStabilizer ⊤ (k + 1) := by
  rw [verbalSeries_two_mul_add_two_eq_inf]
  exact inf_le_right

/-- $\bigcap_{k \ge 0} M_k = \{1\}$. -/
theorem iInf_verbalSeries_eq_bot (d : ℕ) : (⨅ k : ℕ, verbalSeries d k) = ⊥ := by
  rw [eq_bot_iff, ← TreeAut.iInf_levelStabilizer_eq_bot (⊤ : Subgroup (TreeAut (Fin d)))]
  refine le_iInf fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [TreeAut.levelStabilizer_zero]; exact le_top
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    subst hm
    exact (iInf_le _ (2 * m + 2)).trans (verbalSeries_two_mul_add_two_le_levelStabilizer d m)

end VerbalSeriesDefinition

/-! ### 2. Proposition 15 (`clauseI`) -/

section Proposition15

private lemma exists_coord_mul_not_mem_commutator {d : ℕ} (hodd : Odd d)
    {f : Fin d → TreeAut (Fin d)} (hf_prod : (List.ofFn f).prod ∈ commutator (TreeAut (Fin d)))
    {i : Fin d} (hi : f i ∉ commutator (TreeAut (Fin d))) :
    ∃ j : Fin d, j ≠ i ∧ f i * f j ∉ commutator (TreeAut (Fin d)) := by
  have hi_ker : f i ∉ (parityHom d).ker := by rwa [← commutator_eq_ker_parityHom d]
  have hf_ker : (List.ofFn f).prod ∈ (parityHom d).ker := by
    rwa [← commutator_eq_ker_parityHom d]
  have hne_j : ∃ j : Fin d, j ≠ i ∧ parityHom d (f j) ≠ parityHom d (f i) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ s : Fin d, parityHom d (f s) = parityHom d (f i) := by
      intro s
      by_cases hsi : s = i
      · subst hsi; rfl
      · exact hall s hsi
    have hpow : parityHom d (List.ofFn f).prod = (parityHom d (f i)) ^ d := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      calc ∏ s : Fin d, parityHom d (f s)
          = ∏ _ : Fin d, parityHom d (f i) := Finset.prod_congr rfl fun s _ ↦ hconst s
        _ = (parityHom d (f i)) ^ d := by simp
    rw [MonoidHom.mem_ker] at hf_ker hi_ker
    rw [hf_ker] at hpow
    obtain ⟨m, hm⟩ := hodd
    have hpow_odd : (parityHom d (f i)) ^ d = parityHom d (f i) := by
      conv_lhs => arg 2; rw [hm]
      rw [pow_add, pow_mul, parityHom_sq, one_pow, one_mul, pow_one]
    rw [hpow_odd] at hpow
    exact hi_ker hpow.symm
  obtain ⟨j, hij, hj_ne⟩ := hne_j
  refine ⟨j, hij, fun hmem ↦ ?_⟩
  rw [commutator_eq_ker_parityHom, MonoidHom.mem_ker, map_mul] at hmem
  apply hj_ne
  have hsq : parityHom d (f i) * parityHom d (f i) = 1 := by
    rw [← pow_two, parityHom_sq]
  calc parityHom d (f j) = (parityHom d (f i))⁻¹ * 1 := by
        rw [← hmem, inv_mul_cancel_left]
    _ = parityHom d (f i) := by
        have hi_inv : (parityHom d (f i))⁻¹ = parityHom d (f i) :=
          inv_eq_of_mul_eq_one_right hsq
        rw [hi_inv, mul_one]

private lemma rigidLift_singleton_eq_wreathPair {X : Type*} [DecidableEq X] (i₀ : X)
    (x₀ : TreeAut X) :
    TreeAut.rigidLift [i₀] x₀ = wreathPair (fun i : X ↦ if i = i₀ then x₀ else 1) 1 := by
  ext1 w
  cases w with
  | nil => simp
  | cons y u =>
    rw [wreathPair_cons, Equiv.Perm.one_apply]
    by_cases hy : y = i₀
    · subst hy
      simpa using TreeAut.rigidLift_apply_append [y] x₀ u
    · have hnot_pre : ¬ ([i₀] : List X) <+: y :: u := by
        intro hp
        obtain ⟨_, h1, _⟩ := List.cons_prefix_iff.mp hp
        exact hy (List.cons.inj h1).1
      rw [TreeAut.rigidLift_apply_of_not_prefix hnot_pre]
      simp [hy]

private lemma exists_mul_paperConj_mem_sdiff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    ∀ m : ℕ, 1 ≤ m → ∀ h : TreeAut (Fin d),
      h ∈ verbalSeries d m → h ∉ verbalSeries d (m + 1) →
        ∃ x : TreeAut (Fin d),
          h * paperConj h x ∈ verbalSeries d m ∧ h * paperConj h x ∉ verbalSeries d (m + 1) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hh1 hh2
    match m with
    | 0 => omega
    | 1 =>
      have hne1 : h.firstLevelPerm ≠ 1 := fun h1 ↦
        hh2 (Subgroup.mem_inf.mpr ⟨hh1, (TreeAut.mem_levelStabilizer_one_iff).mpr
          ⟨Subgroup.mem_top _, h1⟩⟩)
      obtain ⟨τ, hτ⟩ := exists_mul_paperConj_ne_one_of_ne_one hd hne1
      let x := rootedPermHom τ
      refine ⟨x, Subgroup.mul_mem _ hh1 (by
        simpa [paperConj_def] using (instNormalVerbalSeries d 1).conj_mem _ hh1 x⁻¹),
        fun hmem ↦ hτ ?_⟩
      have hst : (h * paperConj h x).firstLevelPerm = 1 :=
        (TreeAut.mem_levelStabilizer_one_iff.mp (Subgroup.mem_inf.mp hmem).2).2
      simpa [x, paperConj_def] using hst
    | 2 =>
      obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = h := ⟨_, _, wreathPair_firstLevelPerm_inv h⟩
      have hσ : σ = 1 := by
        simpa using (TreeAut.mem_levelStabilizer_one_iff.mp (Subgroup.mem_inf.mp hh1).2).2
      subst hσ
      have hf_prod : (List.ofFn f).prod ∈ commutator (TreeAut (Fin d)) :=
        (mem_commutator_wreathPair_iff.mp (Subgroup.mem_inf.mp hh1).1).1
      have hnot_all : ∃ r : Fin d, f r ∉ commutator (TreeAut (Fin d)) := by
        by_contra hall
        push Not at hall
        exact hh2 ((mem_branchingProduct_iff_wreathPair).mpr ⟨rfl, hall⟩)
      obtain ⟨r, hr⟩ := hnot_all
      obtain ⟨s, _, hrs⟩ := exists_coord_mul_not_mem_commutator hodd hf_prod hr
      let x := rootedPermHom (Equiv.swap r s)
      refine ⟨x, Subgroup.mul_mem _ hh1 (by
        simpa [paperConj_def] using (instNormalVerbalSeries d 2).conj_mem _ hh1 x⁻¹), fun hmem ↦ ?_⟩
      rw [verbalSeries_add_two d (by decide : 1 ≤ 1)] at hmem
      have hprod_eq : wreathPair f 1 * paperConj (wreathPair f 1) x =
          wreathPair (fun i ↦ f i * f (Equiv.swap r s i)) 1 := by
        dsimp [x]
        simp
      rw [hprod_eq, mem_branchingProduct_iff_wreathPair] at hmem
      have hr_mem := hmem.2 r
      rw [Equiv.swap_apply_left, verbalSeries_one] at hr_mem
      exact hrs hr_mem
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := by omega
      rw [verbalSeries_add_two d hm1] at hh1 ⊢
      rw [show m + 3 + 1 = (m + 2) + 2 from rfl, verbalSeries_add_two d (by omega : 1 ≤ m + 2)]
        at hh2 ⊢
      obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = h := ⟨_, _, wreathPair_firstLevelPerm_inv h⟩
      rw [mem_branchingProduct_iff_wreathPair] at hh1 hh2
      rcases hh1 with ⟨rfl, hf⟩
      have hnot : ∃ i₀ : Fin d, f i₀ ∉ verbalSeries d (m + 2) := by
        by_contra hall
        push Not at hall
        exact hh2 ⟨rfl, hall⟩
      obtain ⟨i₀, hi₀⟩ := hnot
      obtain ⟨x₀, hx₀1, hx₀2⟩ := ih (m + 1) (by omega) hm1 (f i₀) (hf i₀) hi₀
      let x := TreeAut.rigidLift [i₀] x₀
      refine ⟨x, ?_, fun hmem ↦ ?_⟩
      · have hconj : paperConj (wreathPair f 1) x ∈
            TreeAut.branchingProduct (verbalSeries d (m + 1)) := by
          have hnorm := normal_branchingProduct_of_normal (verbalSeries d (m + 1))
          simpa [paperConj_def] using
            hnorm.conj_mem _ ((mem_branchingProduct_iff_wreathPair).mpr ⟨rfl, hf⟩) x⁻¹
        exact Subgroup.mul_mem _ ((mem_branchingProduct_iff_wreathPair).mpr ⟨rfl, hf⟩) hconj
      · rw [show x = TreeAut.rigidLift [i₀] x₀ from rfl, rigidLift_singleton_eq_wreathPair,
          wreathPair_conj, wreathPair_mul] at hmem
        simp only [inv_one, Equiv.Perm.coe_one, id_eq, mul_one] at hmem
        rw [mem_branchingProduct_iff_wreathPair] at hmem
        have hcoord := hmem.2 i₀
        simp only [↓reduceIte, mul_assoc] at hcoord
        exact hx₀2 (by simpa [paperConj_def, mul_assoc] using hcoord)

/-- **Proposition 15** (`clauseI`): for odd $d \ge 3$, if $g \in M_k \setminus M_{k+1}$, then
$M_k \le \langle\langle g \rangle\rangle$. -/
theorem verbalSeries_le_endomorphicClosure_of_mem_sdiff {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (k : ℕ) {g : TreeAut (Fin d)} (hg1 : g ∈ verbalSeries d k) (hg2 : g ∉ verbalSeries d (k + 1)) :
    verbalSeries d k ≤ endomorphicClosure g := by
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    match k with
    | 0 =>
      rw [verbalSeries_zero, endomorphicClosure_eq_top_of_not_mem_commutator hd hg2]
    | 1 =>
      rw [verbalSeries_one]
      have hg_st : g ∉ TreeAut.levelStabilizer ⊤ 1 := fun hst ↦
        hg2 (Subgroup.mem_inf.mpr ⟨hg1, hst⟩)
      have hd4 : d ≠ 4 := fun h ↦ by subst h; exact absurd hodd (by decide)
      rw [endomorphicClosure_eq_commutator_of_mem_commutator_not_mem_st1 (by omega) hd4
        hg1 hg_st]
    | 2 =>
      obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
      have hσ : σ = 1 := by
        simpa using (TreeAut.mem_levelStabilizer_one_iff.mp (Subgroup.mem_inf.mp hg1).2).2
      subst hσ
      have hf_prod : (List.ofFn f).prod ∈ commutator (TreeAut (Fin d)) :=
        (mem_commutator_wreathPair_iff.mp (Subgroup.mem_inf.mp hg1).1).1
      have hnot_all : ∃ i : Fin d, f i ∉ commutator (TreeAut (Fin d)) := by
        by_contra hall
        push Not at hall
        exact hg2 ((mem_branchingProduct_iff_wreathPair).mpr ⟨rfl, hall⟩)
      obtain ⟨i, hi⟩ := hnot_all
      obtain ⟨j, hij, ha_not⟩ := exists_coord_mul_not_mem_commutator hodd hf_prod hi
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hswap : ∃ ρ : Equiv.Perm (Fin d), ρ i₀ = i ∧ ρ i₁ = j := by
        let ρ₁ := Equiv.swap i₀ i
        let b := ρ₁ i₁
        have hbi : b ≠ i := fun h ↦ hi₀₁.symm (ρ₁.injective (by simpa [b, ρ₁] using h))
        refine ⟨Equiv.swap b j * ρ₁, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, show ρ₁ i₀ = i from Equiv.swap_apply_left i₀ i,
            Equiv.swap_apply_of_ne_of_ne hbi.symm hij.symm]
        · rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left b j
      obtain ⟨ρ, hρ0, hρ1⟩ := hswap
      let f' : Fin d → TreeAut (Fin d) := fun r ↦ f (ρ r)
      have hf'_mem : wreathPair f' 1 ∈ endomorphicClosure (wreathPair f 1) := by
        have hconj : paperConj (wreathPair f 1) (rootedPermHom ρ) = wreathPair f' 1 := by
          rw [wreathPair_conj_rootedPermHom]; simp [f']
        rw [← hconj]
        have hnorm := instNormalEndomorphicClosure (wreathPair f 1)
        simpa [paperConj_def] using
          hnorm.conj_mem _ (mem_endomorphicClosure_self _) (rootedPermHom ρ)⁻¹
      let ε₁ : Fin d → ℤ := fun r ↦ if r.1 = 1 then -1 else 1
      have h1 : wreathPair (fun r ↦ f' r ^ ε₁ r) 1 ∈ endomorphicClosure (wreathPair f 1) :=
        endomorphicClosure_le_of_mem hf'_mem (normalClosure_singleton_le_endomorphicClosure _
          (wreathPair_zpow_pm_one_mem_normalClosure f' ε₁
            (fun r ↦ by dsimp [ε₁]; split_ifs <;> simp)))
      have hswap01 : wreathPair (fun r ↦ f' (Equiv.swap i₀ i₁ r)) 1 ∈
          endomorphicClosure (wreathPair f 1) := by
        have hconj : paperConj (wreathPair f' 1) (rootedPermHom (Equiv.swap i₀ i₁)) =
            wreathPair (fun r ↦ f' (Equiv.swap i₀ i₁ r)) 1 := by
          rw [wreathPair_conj_rootedPermHom]; simp
        rw [← hconj]
        have hnorm := instNormalEndomorphicClosure (wreathPair f 1)
        simpa [paperConj_def] using
          hnorm.conj_mem _ hf'_mem (rootedPermHom (Equiv.swap i₀ i₁))⁻¹
      let ε₂ : Fin d → ℤ := fun r ↦ if r.1 = 0 then 1 else -1
      have h2 : wreathPair (fun r ↦ (f' (Equiv.swap i₀ i₁ r)) ^ ε₂ r) 1 ∈
          endomorphicClosure (wreathPair f 1) :=
        endomorphicClosure_le_of_mem hswap01 (normalClosure_singleton_le_endomorphicClosure _
          (wreathPair_zpow_pm_one_mem_normalClosure (fun r ↦ f' (Equiv.swap i₀ i₁ r)) ε₂
            (fun r ↦ by dsimp [ε₂]; split_ifs <;> simp)))
      let a := f i * f j
      have hmul_eq : wreathPair (fun r ↦ f' r ^ ε₁ r) 1 *
          wreathPair (fun r ↦ (f' (Equiv.swap i₀ i₁ r)) ^ ε₂ r) 1 =
          wreathPair (fun r : Fin d ↦ if r.1 = 0 then a else if r.1 = 1 then a⁻¹ else 1) 1 := by
        rw [wreathPair_mul, inv_one]
        simp only [Equiv.Perm.coe_one, id_eq, one_mul]
        rw [wreathPair_eq_iff]
        refine ⟨funext fun r ↦ ?_, rfl⟩
        by_cases hr0 : r.1 = 0
        · have hr : r = i₀ := Fin.ext hr0
          rw [hr]; simp [ε₁, ε₂, f', hρ0, hρ1, a, i₀, i₁]
        · by_cases hr1 : r.1 = 1
          · have hr : r = i₁ := Fin.ext hr1
            rw [hr]; simp [ε₁, ε₂, f', hρ0, hρ1, a, i₀, i₁, mul_inv_rev]
          · have hri0 : r ≠ i₀ := fun h ↦ hr0 (congrArg Fin.val h)
            have hri1 : r ≠ i₁ := fun h ↦ hr1 (congrArg Fin.val h)
            simp [ε₁, ε₂, hr0, hr1, Equiv.swap_apply_of_ne_of_ne hri0 hri1]
      have hinv_pair :
          wreathPair (fun r : Fin d ↦ if r.1 = 0 then a else if r.1 = 1 then a⁻¹ else 1) 1 ∈
            endomorphicClosure (wreathPair f 1) :=
        hmul_eq ▸ Subgroup.mul_mem _ h1 h2
      let ε₃ : Fin d → ℤ := fun r ↦ if r.1 = 1 then -1 else 1
      have hpair : wreathPair (fun r : Fin d ↦ if r.1 = 0 ∨ r.1 = 1 then a else 1) 1 ∈
          endomorphicClosure (wreathPair f 1) := by
        have hpm := wreathPair_zpow_pm_one_mem_normalClosure
          (fun r : Fin d ↦ if r.1 = 0 then a else if r.1 = 1 then a⁻¹ else 1) ε₃ (fun r ↦ by
            dsimp [ε₃]; split_ifs <;> simp)
        have heq :
            (fun r : Fin d ↦ (if r.1 = 0 then a else if r.1 = 1 then a⁻¹ else 1) ^ ε₃ r) =
              fun r : Fin d ↦ if r.1 = 0 ∨ r.1 = 1 then a else 1 := by
          ext1 r
          by_cases h0 : r.1 = 0 <;> by_cases h1' : r.1 = 1 <;> simp [ε₃, h0, h1']
        rw [heq] at hpm
        exact endomorphicClosure_le_of_mem hinv_pair
          (normalClosure_singleton_le_endomorphicClosure _ hpm)
      rw [verbalSeries_two]
      exact (commutator_inf_st1_le_endomorphicClosure_pair hd ha_not).trans
        (endomorphicClosure_le_of_mem hpair)
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      rw [verbalSeries_add_two d hk1] at hg1 ⊢
      rw [show k + 3 + 1 = (k + 2) + 2 from rfl, verbalSeries_add_two d (by omega : 1 ≤ k + 2)]
        at hg2
      obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
      rw [mem_branchingProduct_iff_wreathPair] at hg1 hg2
      rcases hg1 with ⟨rfl, hf⟩
      have hnot : ∃ i₀ : Fin d, f i₀ ∉ verbalSeries d (k + 2) := by
        by_contra hall
        push Not at hall
        exact hg2 ⟨rfl, hall⟩
      obtain ⟨i₀, hi₀⟩ := hnot
      obtain ⟨x₀, hx₀1, hx₀2⟩ := exists_mul_paperConj_mem_sdiff hd hodd (k + 1) hk1
        (f i₀) (hf i₀) hi₀
      let x := TreeAut.rigidLift [i₀] x₀
      let f_inv : Fin d → ℤ := fun i ↦ if i = i₀ then 1 else -1
      have h1 : wreathPair (fun i ↦ f i ^ f_inv i) 1 ∈
          endomorphicClosure (wreathPair f 1) :=
        normalClosure_singleton_le_endomorphicClosure _
          (wreathPair_zpow_pm_one_mem_normalClosure f f_inv (fun i ↦ by
            dsimp [f_inv]; split_ifs <;> simp))
      have h2 : paperConj (wreathPair f 1) x ∈ endomorphicClosure (wreathPair f 1) := by
        have hnorm := instNormalEndomorphicClosure (wreathPair f 1)
        simpa [paperConj_def] using hnorm.conj_mem _ (mem_endomorphicClosure_self _) x⁻¹
      have hmul : wreathPair (fun i ↦ f i ^ f_inv i) 1 * paperConj (wreathPair f 1) x =
          wreathPair (fun i ↦ if i = i₀ then f i₀ * paperConj (f i₀) x₀ else 1) 1 := by
        rw [show x = TreeAut.rigidLift [i₀] x₀ from rfl, rigidLift_singleton_eq_wreathPair,
          wreathPair_conj, wreathPair_mul]
        simp only [inv_one, Equiv.Perm.coe_one, id_eq, mul_one]
        rw [wreathPair_eq_iff]
        refine ⟨funext fun i ↦ ?_, rfl⟩
        by_cases hi : i = i₀
        · subst hi; simp [f_inv, paperConj_def, mul_assoc]
        · simp [f_inv, hi]
      have hsingle :
          wreathPair (fun i ↦ if i = i₀ then f i₀ * paperConj (f i₀) x₀ else 1) 1 ∈
            endomorphicClosure (wreathPair f 1) :=
        hmul ▸ Subgroup.mul_mem _ h1 h2
      have hbp := (branchingProduct_endomorphicClosure_le_of_single rfl).trans
        (endomorphicClosure_le_of_mem hsingle)
      exact (branchingProduct_mono (ih (k + 1) (by omega) hx₀1 hx₀2)).trans hbp

end Proposition15

end Papers.arxiv_2402_08501
