module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Shirdareh Haghighi, Amir
   Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard, "Distinguishing Polynomials of
   Graphs", arXiv:2403.19264v1, https://arxiv.org/abs/2403.19264v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19264.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basic Examples of Distinguishing Polynomials (Example 1.4)

Formalizes Example 1.4 and the following remark on paths from Shirdareh Haghighi, Ghazanfari,
and Talebpour Shirazi Fard, *Distinguishing Polynomials of Graphs* (`arXiv:2403.19264`), using
standard Lean axioms:

1. Complete graphs $K_n$: $\mathfrak{D}_k(K_n) = k_{(n)}$.
2. Asymmetric graphs: $\mathfrak{D}_G(X) = X^n \iff \mathrm{Aut}(G)$ is trivial and $|V(G)| = n$.
3. Stars $S_n$: $\mathfrak{D}_k(S_n) = k \cdot k_{(n)}$ for $n \neq 1$, $\mathfrak{D}_k(S_1) =
   k(k-1)$, together with counterexamples for $S_1$ and the printed expanded
   product.
4. $2K_2$ and $C_4$: $\mathfrak{D}_k(2K_2) = \mathfrak{D}_k(C_4) = k(k-1)(k-2)(k+1)$.
5. Adding an isolated vertex to a graph without isolated vertices:
   $\mathfrak{D}_k(G \cup K_1) = k \mathfrak{D}_k(G)$.
6. Paths $P_n$: $\mathfrak{D}_k(P_n) = k^n - k^{\lceil n / 2 \rceil}$ and
   $2 \Phi_k(P_n) = k^n - k^{\lceil n / 2 \rceil}$ for $n \ge 2$ (and $\mathfrak{D}_k(P_1) = k$).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19264

open Polynomial SimpleGraph

variable {V : Type*}

/-! ### Item 1: Complete Graphs -/

/-- Example 1.4(1): for any finite complete graph, the distinguishing polynomial is the falling
factorial polynomial $\mathfrak{D}_{K_V}(X) = X_{(|V|)}$. -/
theorem distinguishingPoly_top [Fintype V] :
    distinguishingPoly (⊤ : SimpleGraph V) = descPochhammer ℤ (Fintype.card V) := by
  classical
  symm
  refine eq_distinguishingPoly_of_eval_nat (⊤ : SimpleGraph V) _ fun k ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, distinguishingCount_eq_natCard,
    Nat.card_eq_fintype_card]
  have heq :
      Fintype.card {c : V → Fin k // (⊤ : SimpleGraph V).IsDistinguishingColoring c} =
        Fintype.card (V ↪ Fin k) :=
    Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c, (SimpleGraph.isDistinguishingColoring_top_iff c).mp hc⟩
        invFun := fun f ↦ ⟨f, (SimpleGraph.isDistinguishingColoring_top_iff f).mpr f.injective⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Example 1.4(1) specialized to `Fin n`: $\mathfrak{D}_{K_n}(X) = X_{(n)}$. -/
theorem distinguishingPoly_top_fin (n : ℕ) :
    distinguishingPoly (⊤ : SimpleGraph (Fin n)) = descPochhammer ℤ n := by
  simpa using (distinguishingPoly_top (V := Fin n))

/-! ### Item 2: Asymmetric Graphs -/

/-- Example 1.4(2): a finite graph `G` has distinguishing polynomial `X ^ n` if and only if `G` is
asymmetric (`Subsingleton (G ≃g G)`) and has `n` vertices. -/
theorem distinguishingPoly_eq_X_pow_iff (G : SimpleGraph V) [Fintype V] (n : ℕ) :
    distinguishingPoly G = Polynomial.X ^ n ↔ Subsingleton (G ≃g G) ∧ Fintype.card V = n := by
  classical
  constructor
  · intro h
    have hcard : Fintype.card V = n := by
      rw [← distinguishingPoly_natDegree G, h, natDegree_X_pow]
    have hcount1 : distinguishingCount G 1 = 1 := by
      have heval := congrArg (Polynomial.eval ((1 : ℕ) : ℤ)) h
      rw [distinguishingPoly_eval_nat] at heval
      simp only [Nat.cast_one, eval_pow, eval_X, one_pow] at heval
      exact_mod_cast heval
    rw [distinguishingCount_eq_natCard] at hcount1
    have hpos : 0 < Nat.card {c : V → Fin 1 // G.IsDistinguishingColoring c} := by omega
    obtain ⟨⟨c, hc⟩⟩ := Nat.card_pos_iff.mp hpos
    have hsub : Subsingleton (G ≃g G) := by
      refine ⟨fun φ ψ ↦ ?_⟩
      have hφ : φ = 1 := hc φ fun v ↦ Subsingleton.elim _ _
      have hψ : ψ = 1 := hc ψ fun v ↦ Subsingleton.elim _ _
      rw [hφ, hψ]
    exact ⟨hsub, hcard⟩
  · rintro ⟨hsub, hcard⟩
    symm
    refine eq_distinguishingPoly_of_eval_nat G (Polynomial.X ^ n) fun k ↦ ?_
    rw [eval_pow, eval_X, distinguishingCount_eq_natCard, Nat.card_eq_fintype_card]
    have hall : ∀ c : V → Fin k, G.IsDistinguishingColoring c :=
      fun _ φ _ ↦ Subsingleton.elim φ 1
    have heq :
        Fintype.card {c : V → Fin k // G.IsDistinguishingColoring c} = Fintype.card (V → Fin k) :=
      Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun c ↦ ⟨c, hall c⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_fun, Fintype.card_fin, hcard]
    push_cast
    rfl

/-! ### Item 3: Stars $S_n$ and Counterexamples -/

/-- Every automorphism of the star graph $S_n$ ($n \neq 1$) fixes the center vertex `0`. -/
private lemma starGraph_aut_fix_zero {n : ℕ} (hn : n ≠ 1)
    (φ : SimpleGraph.starGraph (0 : Fin (n + 1)) ≃g SimpleGraph.starGraph (0 : Fin (n + 1))) :
    φ 0 = 0 := by
  by_contra hne
  have hdeg0 : (SimpleGraph.starGraph (0 : Fin (n + 1))).degree 0 = n := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    omega
  have hdegφ : (SimpleGraph.starGraph (0 : Fin (n + 1))).degree (φ 0) = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hne
  have heq : (SimpleGraph.starGraph (0 : Fin (n + 1))).degree (φ 0) =
      (SimpleGraph.starGraph (0 : Fin (n + 1))).degree 0 :=
    φ.degree_eq 0
  omega

/-- A coloring of the star graph $S_n$ ($n \neq 1$) is distinguishing if and only if it is
injective on the $n$ leaf vertices. -/
private lemma isDistinguishingColoring_starGraph_iff {n : ℕ} (hn : n ≠ 1) {C : Type*}
    (c : Fin (n + 1) → C) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).IsDistinguishingColoring c ↔
      Function.Injective (fun i : Fin n ↦ c i.succ) := by
  constructor
  · intro hc i j hij
    by_contra hne
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.succ j.succ
    have hσ0 : σ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
    let φ : SimpleGraph.starGraph (0 : Fin (n + 1)) ≃g SimpleGraph.starGraph (0 : Fin (n + 1)) :=
      { toEquiv := σ
        map_rel_iff' := by
          intro x y
          simp only [SimpleGraph.starGraph_adj, σ.injective.ne_iff]
          constructor
          · rintro ⟨hxy, h0 | h0⟩
            · exact ⟨hxy, Or.inl (σ.injective (h0.trans hσ0.symm))⟩
            · exact ⟨hxy, Or.inr (σ.injective (h0.trans hσ0.symm))⟩
          · rintro ⟨hxy, rfl | rfl⟩
            · exact ⟨hxy, Or.inl hσ0⟩
            · exact ⟨hxy, Or.inr hσ0⟩ }
    have hpres : ∀ v : Fin (n + 1), c (φ v) = c v := by
      intro v
      change c (Equiv.swap i.succ j.succ v) = c v
      by_cases hvi : v = i.succ
      · subst hvi; simpa using hij.symm
      · by_cases hvj : v = j.succ
        · subst hvj; simpa using hij
        · rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]
    have h1 : φ = 1 := hc φ hpres
    have hfi : φ i.succ = i.succ := by rw [h1]; rfl
    change Equiv.swap i.succ j.succ i.succ = i.succ at hfi
    rw [Equiv.swap_apply_left] at hfi
    exact hne (Fin.succ_injective _ hfi.symm)
  · intro hinj φ hφ
    refine RelIso.ext fun v ↦ ?_
    change φ v = v
    refine Fin.cases ?_ ?_ v
    · exact starGraph_aut_fix_zero hn φ
    · intro i
      have hne0 : φ i.succ ≠ 0 := by
        intro h0
        have := φ.injective (h0.trans (starGraph_aut_fix_zero hn φ).symm)
        exact Fin.succ_ne_zero i this
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne0
      have hcij : c j.succ = c i.succ := by rw [← hj, hφ i.succ]
      rw [hj, hinj hcij]

/-- Example 1.4(3) (repaired domain): for $n \neq 1$, the distinguishing polynomial of the star
$S_n$ on $n + 1$ vertices is $\mathfrak{D}_{S_n}(X) = X \cdot X_{(n)}$. -/
theorem distinguishingPoly_starGraph {n : ℕ} (hn : n ≠ 1) :
    distinguishingPoly (SimpleGraph.starGraph (0 : Fin (n + 1))) =
      Polynomial.X * descPochhammer ℤ n := by
  classical
  symm
  refine eq_distinguishingPoly_of_eval_nat _ _ fun k ↦ ?_
  rw [eval_mul, eval_X, descPochhammer_eval_eq_descFactorial, distinguishingCount_eq_natCard,
    Nat.card_eq_fintype_card]
  have heq :
      Fintype.card {c : Fin (n + 1) → Fin k //
          (SimpleGraph.starGraph (0 : Fin (n + 1))).IsDistinguishingColoring c} =
        Fintype.card (Fin k × (Fin n ↪ Fin k)) :=
    Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦
          (c 0, ⟨fun i ↦ c i.succ, (isDistinguishingColoring_starGraph_iff hn c).mp hc⟩)
        invFun := fun p ↦
          ⟨Fin.cons p.1 p.2,
            (isDistinguishingColoring_starGraph_iff hn (Fin.cons p.1 p.2)).mpr (by
              simpa using p.2.injective)⟩
        left_inv := fun ⟨c, _⟩ ↦ by
          apply Subtype.ext
          funext v
          exact Fin.cases rfl (fun _ ↦ rfl) v
        right_inv := fun ⟨a, f⟩ ↦ by
          apply Prod.ext
          · rfl
          · ext i; rfl }
  rw [heq, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rfl

/-- Special case $S_1 \cong K_2$: the star on $2$ vertices has distinguishing polynomial
$X(X - 1)$. -/
theorem distinguishingPoly_starGraph_one :
    distinguishingPoly (SimpleGraph.starGraph (0 : Fin 2)) = Polynomial.X * (Polynomial.X - 1) := by
  have htop : SimpleGraph.starGraph (0 : Fin 2) = (⊤ : SimpleGraph (Fin 2)) := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.starGraph_adj]
  rw [htop, distinguishingPoly_top_fin 2]
  simp [descPochhammer_succ_right, descPochhammer_zero]

/-- Counterexample for Example 1.4(3): the formula $k k_{(n)}$ fails for $n = 1$
(the star $S_1 \cong K_2$), where $\mathfrak{D}_1(S_1) = 0 \neq 1 \cdot 1_{(1)} = 1$. -/
theorem erratum_example_star_one_counterexample :
    distinguishingPoly (SimpleGraph.starGraph (0 : Fin 2)) ≠
      Polynomial.X * descPochhammer ℤ 1 := by
  rw [distinguishingPoly_starGraph_one]
  intro h
  have heval := congrArg (Polynomial.eval (1 : ℤ)) h
  simp [descPochhammer_succ_right, descPochhammer_zero] at heval

/-- Counterexample for the expanded product in Example 1.4(3): at $n = 3$, the
printed expansion $k^2(k-1)\cdots(k-n+2)$ drops the final factor $(k-n+1)$ and disagrees with
$k k_{(3)} = k^2(k-1)(k-2)$. -/
theorem erratum_example_star_expanded_counterexample :
    Polynomial.X * descPochhammer ℤ 3 ≠ Polynomial.X ^ 2 * (Polynomial.X - 1) := by
  intro h
  have heval := congrArg (Polynomial.eval (2 : ℤ)) h
  simp [descPochhammer_succ_right, descPochhammer_zero] at heval

/-! ### Item 4: $2K_2$ and $C_4$ -/

/-- Characterization of distinguishing colorings of $2K_2 = K_2 \oplus_g K_2$: both edges must be
bicolored and the two edges cannot carry the same unordered pair of colors. -/
private lemma isDistinguishingColoring_twoK2_iff {C : Type*} (c : Fin 2 ⊕ Fin 2 → C) :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsDistinguishingColoring c ↔
      c (Sum.inl 0) ≠ c (Sum.inl 1) ∧ c (Sum.inr 0) ≠ c (Sum.inr 1) ∧
      ¬ (c (Sum.inl 0) = c (Sum.inr 0) ∧ c (Sum.inl 1) = c (Sum.inr 1)) ∧
      ¬ (c (Sum.inl 0) = c (Sum.inr 1) ∧ c (Sum.inl 1) = c (Sum.inr 0)) := by
  let swapK2 : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := by
        intro x y
        simp only [top_adj, (Equiv.swap (0 : Fin 2) 1).injective.ne_iff] }
  constructor
  · intro hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h01
      let φ : (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) :=
        SimpleGraph.Iso.sumCongr swapK2 1
      have hpres : ∀ v, c (φ v) = c v := by
        rintro (x | y)
        · fin_cases x
          · change c (Sum.inl (Equiv.swap (0 : Fin 2) 1 0)) = c (Sum.inl 0)
            simpa using h01.symm
          · change c (Sum.inl (Equiv.swap (0 : Fin 2) 1 1)) = c (Sum.inl 1)
            simpa using h01
        · rfl
      have h1 : φ = 1 := hc φ hpres
      have h0 : φ (Sum.inl 0) = Sum.inl 0 := by rw [h1]; rfl
      change Sum.inl (Equiv.swap (0 : Fin 2) 1 0) = Sum.inl 0 at h0
      simp at h0
    · intro h01
      let φ : (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) :=
        SimpleGraph.Iso.sumCongr 1 swapK2
      have hpres : ∀ v, c (φ v) = c v := by
        rintro (x | y)
        · rfl
        · fin_cases y
          · change c (Sum.inr (Equiv.swap (0 : Fin 2) 1 0)) = c (Sum.inr 0)
            simpa using h01.symm
          · change c (Sum.inr (Equiv.swap (0 : Fin 2) 1 1)) = c (Sum.inr 1)
            simpa using h01
      have h1 : φ = 1 := hc φ hpres
      have h0 : φ (Sum.inr 0) = Sum.inr 0 := by rw [h1]; rfl
      change Sum.inr (Equiv.swap (0 : Fin 2) 1 0) = Sum.inr 0 at h0
      simp at h0
    · rintro ⟨h0, h1⟩
      let φ : (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) :=
        SimpleGraph.Iso.sumComm
      have hpres : ∀ v, c (φ v) = c v := by
        rintro (x | y)
        · fin_cases x
          · change c (Sum.inr 0) = c (Sum.inl 0); exact h0.symm
          · change c (Sum.inr 1) = c (Sum.inl 1); exact h1.symm
        · fin_cases y
          · change c (Sum.inl 0) = c (Sum.inr 0); exact h0
          · change c (Sum.inl 1) = c (Sum.inr 1); exact h1
      have h1' : φ = 1 := hc φ hpres
      have hne : φ (Sum.inl 0) = Sum.inl 0 := by rw [h1']; rfl
      change Sum.inr 0 = Sum.inl 0 at hne
      simp at hne
    · rintro ⟨h0, h1⟩
      let φ : (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) :=
        (SimpleGraph.Iso.sumCongr swapK2 swapK2).trans SimpleGraph.Iso.sumComm
      have hpres : ∀ v, c (φ v) = c v := by
        rintro (x | y)
        · fin_cases x
          · change c (Sum.inr (Equiv.swap (0 : Fin 2) 1 0)) = c (Sum.inl 0)
            simpa using h0.symm
          · change c (Sum.inr (Equiv.swap (0 : Fin 2) 1 1)) = c (Sum.inl 1)
            simpa using h1.symm
        · fin_cases y
          · change c (Sum.inl (Equiv.swap (0 : Fin 2) 1 0)) = c (Sum.inr 0)
            simpa using h1
          · change c (Sum.inl (Equiv.swap (0 : Fin 2) 1 1)) = c (Sum.inr 1)
            simpa using h0
      have h1' : φ = 1 := hc φ hpres
      have hne : φ (Sum.inl 0) = Sum.inl 0 := by rw [h1']; rfl
      change Sum.inr (Equiv.swap (0 : Fin 2) 1 0) = Sum.inl 0 at hne
      simp at hne
  · rintro ⟨hl, hr, hsame, hcross⟩ φ hφ
    have hadjL : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj
        (φ (Sum.inl 0)) (φ (Sum.inl 1)) :=
      φ.map_adj_iff.mpr (by simp)
    have hadjR : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj
        (φ (Sum.inr 0)) (φ (Sum.inr 1)) :=
      φ.map_adj_iff.mpr (by simp)
    have hL0 : φ (Sum.inl 0) = Sum.inl 0 := by
      cases h0 : φ (Sum.inl 0) with
      | inl a =>
        fin_cases a
        · rfl
        · exfalso
          have := hφ (Sum.inl 0)
          rw [h0] at this
          exact hl this.symm
      | inr a =>
        exfalso
        cases h1 : φ (Sum.inl 1) with
        | inl b =>
          rw [h0, h1] at hadjL
          exact SimpleGraph.not_adj_sum_inl_inr b a hadjL.symm
        | inr b =>
          rw [h0, h1] at hadjL
          have hab : a ≠ b := by simpa using hadjL
          have hc0 := hφ (Sum.inl 0)
          have hc1 := hφ (Sum.inl 1)
          rw [h0] at hc0; rw [h1] at hc1
          fin_cases a <;> fin_cases b
          · exact hab rfl
          · exact hsame ⟨hc0.symm, hc1.symm⟩
          · exact hcross ⟨hc0.symm, hc1.symm⟩
          · exact hab rfl
    have hL1 : φ (Sum.inl 1) = Sum.inl 1 := by
      cases h1 : φ (Sum.inl 1) with
      | inl b =>
        fin_cases b
        · exfalso
          have := φ.injective (h1.trans hL0.symm)
          simp at this
        · rfl
      | inr b =>
        exfalso
        rw [hL0, h1] at hadjL
        exact SimpleGraph.not_adj_sum_inl_inr 0 b hadjL
    have hR0 : φ (Sum.inr 0) = Sum.inr 0 := by
      cases h0 : φ (Sum.inr 0) with
      | inl a =>
        exfalso
        fin_cases a
        · have := φ.injective (h0.trans hL0.symm); simp at this
        · have := φ.injective (h0.trans hL1.symm); simp at this
      | inr a =>
        fin_cases a
        · rfl
        · exfalso
          have := hφ (Sum.inr 0)
          rw [h0] at this
          exact hr this.symm
    have hR1 : φ (Sum.inr 1) = Sum.inr 1 := by
      cases h1 : φ (Sum.inr 1) with
      | inl b =>
        exfalso
        rw [hR0, h1] at hadjR
        exact SimpleGraph.not_adj_sum_inl_inr b 0 hadjR.symm
      | inr b =>
        fin_cases b
        · exfalso
          have := φ.injective (h1.trans hR0.symm)
          simp at this
        · rfl
    refine RelIso.ext fun v ↦ ?_
    rcases v with x | y
    · fin_cases x
      · exact hL0
      · exact hL1
    · fin_cases y
      · exact hR0
      · exact hR1

/-- Example 1.4(4a): the distinguishing polynomial of $2K_2$ is
$X(X - 1)(X - 2)(X + 1)$. -/
theorem distinguishingPoly_twoK2 :
    distinguishingPoly ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X + 1) := by
  classical
  symm
  refine eq_distinguishingPoly_of_eval_nat _ _ fun k ↦ ?_
  rw [distinguishingCount_eq_natCard, Nat.card_eq_fintype_card]
  let P : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hPcard : P.card = k * k - k := by
    simp [P, Finset.offDiag_card]
  have hpair_eq :
      Fintype.card {c : Fin 2 ⊕ Fin 2 → Fin k //
          ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsDistinguishingColoring c} =
        Fintype.card (Σ p : P, {q : P // q.1 ≠ p.1 ∧ q.1 ≠ p.1.swap}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ by
          have h := (isDistinguishingColoring_twoK2_iff c).mp hc
          refine ⟨⟨(c (Sum.inl 0), c (Sum.inl 1)), Finset.mem_offDiag.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _, h.1⟩⟩,
            ⟨⟨(c (Sum.inr 0), c (Sum.inr 1)), Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, h.2.1⟩⟩, ?_, ?_⟩⟩
          · intro heq
            exact h.2.2.1 ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
          · intro heq
            exact h.2.2.2 ⟨(congrArg Prod.snd heq).symm, (congrArg Prod.fst heq).symm⟩
        invFun := fun ⟨⟨p, hp⟩, ⟨⟨q, hq⟩, hne1, hne2⟩⟩ ↦ by
          refine ⟨Sum.elim (fun i ↦ if i = 0 then p.1 else p.2)
              (fun j ↦ if j = 0 then q.1 else q.2),
            (isDistinguishingColoring_twoK2_iff _).mpr ?_⟩
          have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
          have hqne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
          refine ⟨by simpa using hpne, by simpa using hqne, ?_, ?_⟩
          · rintro ⟨h0, h1⟩
            change p.1 = q.1 at h0
            change p.2 = q.2 at h1
            exact hne1 (Prod.ext h0.symm h1.symm)
          · rintro ⟨h0, h1⟩
            change p.1 = q.2 at h0
            change p.2 = q.1 at h1
            exact hne2 (Prod.ext h1.symm h0.symm)
        left_inv := fun ⟨c, _⟩ ↦ by
          apply Subtype.ext
          funext v
          rcases v with x | y
          · fin_cases x <;> rfl
          · fin_cases y <;> rfl
        right_inv := fun ⟨⟨⟨p1, p2⟩, _⟩, ⟨⟨⟨q1, q2⟩, _⟩, _, _⟩⟩ ↦ rfl }
  have hfib : ∀ p : P,
      Fintype.card {q : P // q.1 ≠ p.1 ∧ q.1 ≠ p.1.swap} = P.card - 2 := by
    intro ⟨p, hp⟩
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hpswap : p.swap ∈ P :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpne.symm⟩
    have hpswap_ne : p.swap ≠ p := fun h ↦ hpne (congrArg Prod.fst h).symm
    have heq : Fintype.card {q : P // q.1 ≠ p ∧ q.1 ≠ p.swap} =
        ((P.erase p).erase p.swap).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨q, hq⟩, h1, h2⟩ ↦
            ⟨q, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hq⟩⟩⟩
          invFun := fun ⟨q, hq⟩ ↦
            ⟨⟨q, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)⟩,
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1,
              (Finset.mem_erase.mp hq).1⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpswap_ne, hpswap⟩),
      Finset.card_erase_of_mem hp]
    omega
  rw [hpair_eq, Fintype.card_sigma]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, hPcard]
  rcases k with _ | _ | k
  · simp
  · simp
  · have hge : 2 ≤ (k + 2) * (k + 2) - (k + 2) := by
      have : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) := by
        zify [Nat.le_mul_self (k + 2)]
        ring
      rw [this]
      nlinarith
    have hle : k + 2 ≤ (k + 2) * (k + 2) := Nat.le_mul_self (k + 2)
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_ofNat]
    zify [hge, hle]
    ring

/-- Example 1.4(4b): the cycle $C_4$ has the same distinguishing polynomial as $2K_2$, since
$C_4^c \cong 2K_2$. -/
theorem distinguishingPoly_cycleGraph_four :
    distinguishingPoly (SimpleGraph.cycleGraph 4) =
      distinguishingPoly ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  rw [← distinguishingPoly_compl (SimpleGraph.cycleGraph 4)]
  refine distinguishingPoly_eq_of_iso
    { toFun := fun i ↦
        match i with
        | 0 => Sum.inl 0
        | 1 => Sum.inr 0
        | 2 => Sum.inl 1
        | 3 => Sum.inr 1
      invFun := fun x ↦
        match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 2
        | Sum.inr 0 => 1
        | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with a | b
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;>
          simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.top_adj,
            SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj] <;>
          decide }

/-! ### Item 5: Adding an Isolated Vertex -/

/-- Every automorphism of `G ⊕g K₁` fixes the isolated vertex when `G` has no isolated vertices. -/
private lemma aut_sum_unit_fix_inr {G : SimpleGraph V} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (φ : G ⊕g (⊤ : SimpleGraph Unit) ≃g G ⊕g (⊤ : SimpleGraph Unit)) :
    φ (Sum.inr ()) = Sum.inr () := by
  cases h : φ (Sum.inr ()) with
  | inr u => rfl
  | inl v =>
    exfalso
    obtain ⟨w, hvw⟩ := hno v
    have hadj : (G ⊕g (⊤ : SimpleGraph Unit)).Adj (φ (Sum.inr ())) (Sum.inl w) := by
      rw [h]
      exact SimpleGraph.sum_adj_inl.mpr hvw
    have hadj' : (G ⊕g (⊤ : SimpleGraph Unit)).Adj (Sum.inr ()) (φ.symm (Sum.inl w)) := by
      have := φ.symm.map_adj_iff.mpr hadj
      simpa using this
    cases hw : φ.symm (Sum.inl w) with
    | inl z =>
      rw [hw] at hadj'
      exact SimpleGraph.not_adj_sum_inl_inr z () hadj'.symm
    | inr u =>
      rw [hw] at hadj'
      simp at hadj'

/-- Restricting an automorphism of `G ⊕g K₁` to `G` when `G` has no isolated vertices. -/
private def restrictAutSumUnit {G : SimpleGraph V} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (φ : G ⊕g (⊤ : SimpleGraph Unit) ≃g G ⊕g (⊤ : SimpleGraph Unit)) : G ≃g G :=
  let toFun : V → V := fun v ↦
    match h : φ (Sum.inl v) with
    | Sum.inl w => w
    | Sum.inr () =>
      False.elim (by
        have := φ.injective (h.trans (aut_sum_unit_fix_inr hno φ).symm)
        simp at this)
  let invFun : V → V := fun v ↦
    match h : φ.symm (Sum.inl v) with
    | Sum.inl w => w
    | Sum.inr () =>
      False.elim (by
        have := φ.symm.injective (h.trans (aut_sum_unit_fix_inr hno φ.symm).symm)
        simp at this)
  have hto : ∀ v : V, Sum.inl (toFun v) = φ (Sum.inl v) := by
    intro v
    dsimp only [toFun]
    split
    · next h => exact h.symm
    · next h =>
      exfalso
      have := φ.injective (h.trans (aut_sum_unit_fix_inr hno φ).symm)
      simp at this
  have hinv : ∀ v : V, Sum.inl (invFun v) = φ.symm (Sum.inl v) := by
    intro v
    dsimp only [invFun]
    split
    · next h => exact h.symm
    · next h =>
      exfalso
      have := φ.symm.injective (h.trans (aut_sum_unit_fix_inr hno φ.symm).symm)
      simp at this
  { toFun := toFun
    invFun := invFun
    left_inv := fun v ↦ Sum.inl.inj (by rw [hinv, hto, RelIso.symm_apply_apply])
    right_inv := fun v ↦ Sum.inl.inj (by rw [hto, hinv, RelIso.apply_symm_apply])
    map_rel_iff' := by
      intro u v
      dsimp only [Equiv.coe_fn_mk]
      rw [← SimpleGraph.sum_adj_inl (H := (⊤ : SimpleGraph Unit)), hto u, hto v,
        φ.map_adj_iff, SimpleGraph.sum_adj_inl] }

private lemma restrictAutSumUnit_apply {G : SimpleGraph V} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (φ : G ⊕g (⊤ : SimpleGraph Unit) ≃g G ⊕g (⊤ : SimpleGraph Unit)) (v : V) :
    Sum.inl (restrictAutSumUnit hno φ v) = φ (Sum.inl v) := by
  dsimp only [restrictAutSumUnit, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  split
  · next h => exact h.symm
  · next h =>
    exfalso
    have := φ.injective (h.trans (aut_sum_unit_fix_inr hno φ).symm)
    simp at this

/-- When `G` has no isolated vertices, a coloring of `G ⊕g K₁` is distinguishing if and only if
its restriction to `G` is distinguishing. -/
private lemma isDistinguishingColoring_sum_unit_iff {G : SimpleGraph V}
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) {C : Type*} (c : V ⊕ Unit → C) :
    (G ⊕g (⊤ : SimpleGraph Unit)).IsDistinguishingColoring c ↔
      G.IsDistinguishingColoring (c ∘ Sum.inl) := by
  constructor
  · intro hc ψ hψ
    let φ : G ⊕g (⊤ : SimpleGraph Unit) ≃g G ⊕g (⊤ : SimpleGraph Unit) :=
      SimpleGraph.Iso.sumCongr ψ 1
    have hpres : ∀ x, c (φ x) = c x := by
      rintro (v | ⟨⟩)
      · exact hψ v
      · rfl
    have h1 : φ = 1 := hc φ hpres
    refine RelIso.ext fun v ↦ ?_
    have hv : φ (Sum.inl v) = Sum.inl v := by rw [h1]; rfl
    exact Sum.inl.inj hv
  · intro hc φ hφ
    have hψ : restrictAutSumUnit hno φ = 1 := hc (restrictAutSumUnit hno φ) fun v ↦ by
      change c (Sum.inl (restrictAutSumUnit hno φ v)) = c (Sum.inl v)
      rw [restrictAutSumUnit_apply, hφ]
    refine RelIso.ext fun x ↦ ?_
    rcases x with v | ⟨⟩
    · rw [← restrictAutSumUnit_apply hno φ v, hψ]
      rfl
    · exact aut_sum_unit_fix_inr hno φ

/-- Example 1.4(5): if `G` has no isolated vertex, then
$\mathfrak{D}_{G \cup K_1}(X) = X \cdot \mathfrak{D}_G(X)$. -/
theorem distinguishingPoly_sum_unit_of_no_isolated (G : SimpleGraph V) [Fintype V]
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) :
    distinguishingPoly (G ⊕g (⊤ : SimpleGraph Unit)) = Polynomial.X * distinguishingPoly G := by
  classical
  symm
  refine eq_distinguishingPoly_of_eval_nat _ _ fun k ↦ ?_
  rw [eval_mul, eval_X, distinguishingPoly_eval_nat, distinguishingCount_eq_natCard,
    distinguishingCount_eq_natCard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have heq :
      Fintype.card {c : V ⊕ Unit → Fin k //
          (G ⊕g (⊤ : SimpleGraph Unit)).IsDistinguishingColoring c} =
        Fintype.card (Fin k × {c : V → Fin k // G.IsDistinguishingColoring c}) :=
    Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦
          (c (Sum.inr ()), ⟨c ∘ Sum.inl, (isDistinguishingColoring_sum_unit_iff hno c).mp hc⟩)
        invFun := fun ⟨a, ⟨cG, hcG⟩⟩ ↦
          ⟨Sum.elim cG (fun _ ↦ a),
            (isDistinguishingColoring_sum_unit_iff hno _).mpr (by simpa using hcG)⟩
        left_inv := fun ⟨c, _⟩ ↦ by
          apply Subtype.ext
          funext x
          rcases x with v | ⟨⟩ <;> rfl
        right_inv := fun ⟨a, ⟨cG, _⟩⟩ ↦ rfl }
  rw [heq, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rfl

/-! ### Item 6: Paths $P_n$ and Non-Equivalent Count $\Phi_k(P_n)$ -/

/-- For `2 ≤ n`, the reversal automorphism of `pathGraph n` is nontrivial. -/
private lemma pathGraphRevIso_ne_one {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.pathGraphRevIso n ≠ 1 := by
  intro h
  have h0 : TauCeti.pathGraphRevIso n ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [h]; rfl
  rw [TauCeti.pathGraphRevIso_apply] at h0
  have hval := congrArg Fin.val h0
  simp [Fin.val_rev] at hval
  omega

/-- For `2 ≤ n`, the automorphism group of `pathGraph n` has cardinality `2`. -/
private lemma natCard_aut_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) = 2 := by
  have hne := pathGraphRevIso_ne_one hn
  let e : Bool ≃ (SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) :=
    Equiv.ofBijective (fun b ↦ if b then TauCeti.pathGraphRevIso n else 1)
      ⟨by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd h.symm hne
        · exact absurd h hne
        · rfl,
       fun φ ↦ by
        rcases SimpleGraph.pathGraph_aut_eq_one_or_rev hn φ with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For `2 ≤ n`, a coloring of `pathGraph n` is distinguishing if and only if it is not
palindromic (symmetric under `Fin.rev`). -/
private lemma isDistinguishingColoring_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {C : Type*}
    (c : Fin n → C) :
    (SimpleGraph.pathGraph n).IsDistinguishingColoring c ↔ ¬ ∀ i : Fin n, c i.rev = c i := by
  constructor
  · intro hc hsym
    have h1 : TauCeti.pathGraphRevIso n = 1 := hc (TauCeti.pathGraphRevIso n) fun i ↦ by
      rw [TauCeti.pathGraphRevIso_apply]
      exact hsym i
    exact pathGraphRevIso_ne_one hn h1
  · intro hnsym φ hφ
    rcases SimpleGraph.pathGraph_aut_eq_one_or_rev hn φ with rfl | rfl
    · rfl
    · exfalso
      apply hnsym
      intro i
      simpa [TauCeti.pathGraphRevIso_apply] using hφ i

/-- For `2 ≤ n`, the number of distinguishing $k$-colorings of `pathGraph n` is
$k^n - k^{\lceil n / 2 \rceil}$. -/
private lemma distinguishingCount_pathGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    distinguishingCount (SimpleGraph.pathGraph n) k = k ^ n - k ^ ((n + 1) / 2) := by
  classical
  rw [distinguishingCount_eq_natCard, Nat.card_eq_fintype_card]
  have hsym_card :
      Fintype.card {c : Fin n → Fin k // ∀ i : Fin n, c i.rev = c i} = k ^ ((n + 1) / 2) := by
    have heq :
        Fintype.card {c : Fin n → Fin k // ∀ i : Fin n, c i.rev = c i} =
          Fintype.card (Fin ((n + 1) / 2) → Fin k) :=
      Fintype.card_congr
        { toFun := fun ⟨c, _⟩ j ↦ c ⟨j.1, by omega⟩
          invFun := fun f ↦
            ⟨fun i ↦ if h : i.1 < (n + 1) / 2 then f ⟨i.1, h⟩ else f ⟨n - 1 - i.1, by omega⟩,
              fun i ↦ by
                dsimp only
                split_ifs with h1 h2 h2
                · congr 1
                  ext
                  simp only [Fin.val_rev] at h1 ⊢
                  omega
                · congr 1
                  ext
                  simp only [Fin.val_rev]
                  omega
                · congr 1
                  ext
                  simp only [Fin.val_rev]
                  omega
                · exfalso
                  simp only [Fin.val_rev] at h1
                  omega⟩
          left_inv := fun ⟨c, hc⟩ ↦ by
            apply Subtype.ext
            funext i
            dsimp only
            split_ifs with h
            · rfl
            · have hi : (⟨n - 1 - i.1, by omega⟩ : Fin n) = i.rev := by
                ext; simp only [Fin.val_rev]; omega
              rw [hi, hc i]
          right_inv := fun f ↦ by
            funext j
            simp [j.isLt] }
    rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hdist_eq :
      Fintype.card {c : Fin n → Fin k // (SimpleGraph.pathGraph n).IsDistinguishingColoring c} =
        Fintype.card {c : Fin n → Fin k // ¬ ∀ i : Fin n, c i.rev = c i} :=
    Fintype.card_congr
      (Equiv.subtypeEquivRight fun c ↦ isDistinguishingColoring_pathGraph_iff hn c)
  have hsum := Fintype.card_subtype_compl (fun c : Fin n → Fin k ↦ ∀ i : Fin n, c i.rev = c i)
  rw [hdist_eq, hsum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsym_card]

/-- Example 1.4(6): for `2 ≤ n`, the distinguishing polynomial of the path $P_n$ is
$\mathfrak{D}_{P_n}(X) = X^n - X^{\lceil n / 2 \rceil}$. -/
theorem distinguishingPoly_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    distinguishingPoly (SimpleGraph.pathGraph n) =
      Polynomial.X ^ n - Polynomial.X ^ ((n + 1) / 2) := by
  symm
  refine eq_distinguishingPoly_of_eval_nat _ _ fun k ↦ ?_
  rw [eval_sub, eval_pow, eval_pow, eval_X, distinguishingCount_pathGraph hn k]
  have hle : k ^ ((n + 1) / 2) ≤ k ^ n := by
    rcases k with _ | k
    · have h1 : (n + 1) / 2 ≠ 0 := by omega
      have h2 : n ≠ 0 := by omega
      simp [zero_pow h1, zero_pow h2]
    · exact Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
  exact (Nat.cast_sub hle).symm

/-- Degenerate path $P_1 \cong K_1$: $\mathfrak{D}_{P_1}(X) = X$. -/
theorem distinguishingPoly_pathGraph_one :
    distinguishingPoly (SimpleGraph.pathGraph 1) = Polynomial.X := by
  have hsub : Subsingleton (SimpleGraph.pathGraph 1 ≃g SimpleGraph.pathGraph 1) :=
    ⟨fun φ ψ ↦ RelIso.ext fun v ↦ Subsingleton.elim _ _⟩
  simpa using (distinguishingPoly_eq_X_pow_iff (SimpleGraph.pathGraph 1) 1).mpr ⟨hsub, by simp⟩

/-- Remark following Example 1.4: for `2 ≤ n`, the number of non-equivalent distinguishing
$k$-colorings of $P_n$ satisfies $2 \Phi_k(P_n) = k^n - k^{\lceil n / 2 \rceil}$. -/
theorem two_mul_nonEquivDistinguishingCount_pathGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 * nonEquivDistinguishingCount (SimpleGraph.pathGraph n) k =
      k ^ n - k ^ ((n + 1) / 2) := by
  have h := (distinguishingCount_eq_sum_nonEquiv_and_Phi (SimpleGraph.pathGraph n) k).2
  rw [distinguishingCount_pathGraph hn k, natCard_aut_pathGraph hn, mul_comm] at h
  exact h.symm

end Papers.arxiv_2403_19264

end
