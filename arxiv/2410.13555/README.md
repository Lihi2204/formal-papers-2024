# On a Product of Three Theta Functions and Mixed Ternary Polygonal Representations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nasser Abdo Saeed Bulkhali, Gedela Kavya Keerthana, and Ranganatha Dasappa**, *"On a product of three theta functions and the number of representations of integers as mixed ternary sums involving squares, triangular, pentagonal and octagonal numbers"*, `arXiv:2410.13555v1`.

## Formalization Notes

The notes below record 16 typographical and indexing discrepancies observed in the Section 5 representation identities of `pro-3theta-repers.tex` (`arXiv:2410.13555v1`). Throughout the paper, $N \in \mathbb{N}_0$ denotes a non-negative integer, and every ternary representation count vanishes at negative integer arguments (`pro-3theta-repers.tex`, Section 1, p. 2). Each item below pairs a concrete compiling numerical counterexample in `Papers/arxiv_2410_13555/ErrataCounterexamples.lean` with the amended identity proved under standard Lean axioms in the corresponding Section 5 module.

---

### 1. Remark 5.3 (following Theorem 5.1), second equation (`pro-3theta-repers.tex`, line 891; `arXiv:2410.13555v1`)

- **Printed statement**: $rT(1,1,1; 2N) = 4\,T(1,2,2; N)$ for every non-negative integer $N$.
- **Note**: Line 890 already states the even-argument case $rT(1,1,1; 2N) = Rt(1,1,1; N)$; line 891 repeats $2N$ on the left-hand side in place of the odd argument $2N + 1$ arising from $rT(1,1,1; 2N + 1) = 4\,T(2,4,4; 2N) = 4\,T(1,2,2; N)$. At $N = 0$, $rT(1,1,1; 0) = 1 \neq 4 = 4\,T(1,2,2; 0)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_athm1_remark_L891` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $rT(1,1,1; 2N + 1) = 4\,T(1,2,2; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.athm1_remark_odd` and `Papers.arxiv_2410_13555.athm1_remark` (`ApplicationsA1.lean`).

### 2. Theorem 5.13, second equation (`pro-3theta-repers.tex`, line 1129; `arXiv:2410.13555v1`)

- **Printed statement**: $Rp(3,3,2; 4N + 3) = 4\,tpg(3,2,1; N)$ for every non-negative integer $N$.
- **Note**: Both the first equation of Theorem 5.13 (line 1128) and the proof's generating-function identity $\varphi^2(q^3)X(q^4) = \varphi(q^6)X^2(q^2) - 2q^2\varphi(q^6)\psi(q^{12})Y(q^2) + 4q^3\psi(q^{12})X(q^8)Y(q^4)$ (line 1136), as well as Corollary 11 at line 1142 ($3l^2 + 3m^2 + 4p_n$), have third weight $4$, whereas line 1129 prints third weight $2$. At $N = 2$, $Rp(3,3,2; 11) = 0 \neq 4 = 4\,tpg(3,2,1; 2)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_athm11_L1129` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Rp(3,3,4; 4N + 3) = 4\,tpg(3,2,1; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.athm11` (`ApplicationsA2.lean`).

### 3. Theorem 5.13, third equation (`pro-3theta-repers.tex`, line 1130; `arXiv:2410.13555v1`)

- **Printed statement**: $Rp(3,3,2; 4N + 1) = 0$ for every non-negative integer $N$.
- **Note**: As in line 1129, the third weight is printed as $2$ instead of $4$, whereas the $(4N + 1)$-th coefficient of $\varphi^2(q^3)X(q^4)$ counts representations by $3l^2 + 3m^2 + 4p_n$. At $N = 1$, $Rp(3,3,2; 5) = 4 \neq 0$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_athm11_L1130` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Rp(3,3,4; 4N + 1) = 0$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.athm11` and `Papers.arxiv_2410_13555.athm11_cor` (`ApplicationsA2.lean`).

### 4. Theorem 5.15, equation 14 (`pro-3theta-repers.tex`, line 1179; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,7,7; 4N) = Rt(7,14,4; N) + Rt(2,7,12; N - 3)$ for every non-negative integer $N$.
- **Note**: In the 4-dissection of $\psi(q^2)\psi^2(q^7)$, the index-$0$ branch modulo $4$ is $\varphi(q^7)\varphi(q^{14})\psi(q^4) + q^3\varphi(q^2)\varphi(q^7)\psi(q^{28})$, giving third weight $28$ rather than $12$ in the second summand. At $N = 15$, $T(2,7,7; 60) = 0 \neq 1 = Rt(7,14,4; 15) + Rt(2,7,12; 12)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1179` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,7,7; 4N) = Rt(7,14,4; N) + Rt(2,7,28; N - 3)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq14` and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 5. Theorem 5.15, equation 21 (`pro-3theta-repers.tex`, line 1186; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,5,5; 4N + 1) = 2\,tP(10,4,5; N - 1) + 2\,T(10,12,15; N - 4)$ for every non-negative integer $N$.
- **Note**: In the 4-dissection of $\psi(q^2)\psi^2(q^5)$ obtained from $\psi(q)\psi(q^5)$, the $(4N + 1)$-branch equals $2q\psi(q^{10})X(q^4)X(q^5) + 4q^4\psi(q^{10})\psi(q^{12})\psi(q^{15})$, so the coefficient multiplying $T(10,12,15; N - 4)$ is $4$ rather than $2$. At $N = 4$, $T(2,5,5; 17) = 4 \neq 2 = 2\,tP(10,4,5; 3) + 2\,T(10,12,15; 0)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1186` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,5,5; 4N + 1) = 2\,tP(10,4,5; N - 1) + 4\,T(10,12,15; N - 4)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq21` and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 6. Theorem 5.15, equation 25 (`pro-3theta-repers.tex`, line 1190; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,5,5; 4N + 3) = 2\,tpg(10,20,1; N - 1) + 4\,T(3,10,6; N - 8)$ for every non-negative integer $N$.
- **Note**: In the 4-dissection of $\psi(q^2)\psi^2(q^5)$, the $(4N + 3)$-branch is $2q\psi(q^{10})X(q)X(q^{20}) + 4q^8\psi(q^3)\psi(q^{10})\psi(q^{60})$, where $\psi(q^{10})X(q)X(q^{20})$ involves two pentagonal factors ($tP(10,1,20; N - 1)$) rather than $tpg(10,20,1; N - 1)$ and $\psi(q^{60})$ gives weight $60$ rather than $6$. At $N = 3$, $T(2,5,5; 15) = 2 \neq 0 = 2\,tpg(10,20,1; 2) + 4\,T(3,10,6; -5)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1190` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,5,5; 4N + 3) = 2\,tP(10,1,20; N - 1) + 4\,T(3,10,60; N - 8)$ (together with the companion 4-dissection identity $T(2,5,5; 4N + 3) = 2\,tpg(10,5,2; N - 1) + 2\,rT(6,10,15; N - 2)$) for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq25`, `Papers.arxiv_2410_13555.aathm3_eq25_alt`, and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 7. Theorem 5.15, equation 26 (`pro-3theta-repers.tex`, line 1191; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,5,5; 20N + 11) = 2\,tpg(10,5,2; 5N + 1) + 2\,rT(12,2,3; N)$ for every non-negative integer $N$.
- **Note**: Substituting the 5-dissection $\varphi(q^6) = \varphi(q^{150}) + 2q^6 f(q^{90}, q^{210}) + 2q^{24} f(q^{30}, q^{270})$ into $rT(6,10,15; 5N)$ extracts the coefficient of $q^{5N}$ in $\varphi(q^{150})\psi(q^{10})\psi(q^{15})$, giving first weight $150 / 5 = 30$ rather than $12$. At $N = 12$, $T(2,5,5; 251) = 4 \neq 8 = 2\,tpg(10,5,2; 61) + 2\,rT(12,2,3; 12)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1191` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,5,5; 20N + 11) = 2\,tpg(10,5,2; 5N + 1) + 2\,rT(30,2,3; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq26` and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 8. Theorem 5.15, equation 28 (`pro-3theta-repers.tex`, line 1193; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,5,5; 20N + 7) = 2\,tpg(10,5,2; 5N)$ for every non-negative integer $N$.
- **Note**: Setting $N \mapsto 5N + 1$ in $T(2,5,5; 4N + 3) = 2\,tpg(10,5,2; N - 1) + 2\,rT(6,10,15; N - 2)$ leaves $2\,rT(6,10,15; 5N - 1)$, whose generating-series residue class $4 \pmod 5$ receives the non-zero 5-dissection summand $2q^{24}f(q^{30}, q^{270})\psi(q^{10})\psi(q^{15})$ ($24 \equiv 4 \pmod 5$). At $N = 5$, $T(2,5,5; 107) = 8 \neq 4 = 2\,tpg(10,5,2; 25)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1193` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,5,5; 20N + 7) = 2\,tpg(10,5,2; 5N) + 4\,\mathrm{repCount}(t_l, t_m, 30n^2 - 24n + 5; 2, 3, 1; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq28`, `Papers.arxiv_2410_13555.aathm3_eq28_coeff`, and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 9. Theorem 5.15, equation 29 (`pro-3theta-repers.tex`, line 1194; `arXiv:2410.13555v1`)

- **Printed statement**: $T(2,5,5; 20N + 15) = 2\,tpg(10,5,2; 5N + 2)$ for every non-negative integer $N$.
- **Note**: Setting $N \mapsto 5N + 3$ in $T(2,5,5; 4N + 3) = 2\,tpg(10,5,2; N - 1) + 2\,rT(6,10,15; N - 2)$ leaves $2\,rT(6,10,15; 5N + 1)$, whose residue class $1 \pmod 5$ receives the non-zero 5-dissection summand $2q^6 f(q^{90}, q^{210})\psi(q^{10})\psi(q^{15})$ ($6 \equiv 1 \pmod 5$). At $N = 1$, $T(2,5,5; 35) = 6 \neq 2 = 2\,tpg(10,5,2; 7)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm3_L1194` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $T(2,5,5; 20N + 15) = 2\,tpg(10,5,2; 5N + 2) + 4\,\mathrm{repCount}(t_l, t_m, 30n^2 - 12n + 1; 2, 3, 1; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm3_eq29`, `Papers.arxiv_2410_13555.aathm3_eq29_coeff`, and `Papers.arxiv_2410_13555.aathm3` (`ApplicationsB1.lean`).

### 10. Theorem 5.16, second equation (`pro-3theta-repers.tex`, line 1206; `arXiv:2410.13555v1`)

- **Printed statement**: $rtg(3,12,1; 2N + 1) = tP(6,1,1; N)$ for every non-negative integer $N$.
- **Note**: Since $\varphi(q^3)Y(q) = X(q^2)Y(q^4) + qY^2(q^2)$, the odd part of $\varphi(q^3)\psi(q^{12})Y(q)$ is $q\psi(q^{12})Y^2(q^2)$, which involves two octagonal factors $Y(q^2)$ ($tG(6,1,1; N)$) rather than two pentagonal factors ($tP(6,1,1; N)$). At $N = 2$, $rtg(3,12,1; 5) = 1 \neq 3 = tP(6,1,1; 2)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_thm1203_L1206` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $rtg(3,12,1; 2N + 1) = tG(6,1,1; N)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.thm_1203_eq2` and `Papers.arxiv_2410_13555.thm_1203` (`ApplicationsB2.lean`).

### 11. Theorem 5.16, eleventh equation (`pro-3theta-repers.tex`, line 1215; `arXiv:2410.13555v1`)

- **Printed statement**: $Tg(3,3,1; 2N) = rtg(3,6,1; 2N) + tP(3,2,2; N)$ for every non-negative integer $N$.
- **Note**: Because $\psi^2(q^3) = \varphi(q^3)\psi(q^6)$, the generating series $\psi^2(q^3)Y(q)$ and $\varphi(q^3)\psi(q^6)Y(q)$ coincide identically, so $Tg(3,3,1; M) = rtg(3,6,1; M)$ without the extra summand $+ tP(3,2,2; N)$. At $N = 0$, $Tg(3,3,1; 0) = 1 \neq 2 = rtg(3,6,1; 0) + tP(3,2,2; 0)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_thm1203_L1215` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Tg(3,3,1; 2N) = rtg(3,6,1; 2N)$ for all $N \in \mathbb{N}$ (and $Tg(3,3,1; N) = rtg(3,6,1; N)$ for all $N \in \mathbb{Z}$), proved in `Papers.arxiv_2410_13555.tg_three_three_one_eq`, `Papers.arxiv_2410_13555.thm_1203_eq11`, and `Papers.arxiv_2410_13555.thm_1203` (`ApplicationsB2.lean`).

### 12. Theorem 5.16, twelfth equation & Theorem 5.17 duplicate (`pro-3theta-repers.tex`, lines 1216 and 1224; `arXiv:2410.13555v1`)

- **Printed statement**: $Tg(3,3,1; 2N + 1) = rtg(3,6,1; 2N + 1) + tG(3,1,1; N)$ for every non-negative integer $N$.
- **Note**: By the same identity $\psi^2(q^3)Y(q) = \varphi(q^3)\psi(q^6)Y(q)$, the extra summand $+ tG(3,1,1; N)$ is absent (line 1224 in Theorem 5.17 repeats line 1216 verbatim). At $N = 0$, $Tg(3,3,1; 1) = 1 \neq 2 = rtg(3,6,1; 1) + tG(3,1,1; 0)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_thm1203_L1216` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Tg(3,3,1; 2N + 1) = rtg(3,6,1; 2N + 1)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.tg_three_three_one_eq`, `Papers.arxiv_2410_13555.thm_1203_eq12`, and `Papers.arxiv_2410_13555.thm_1203` (`ApplicationsB2.lean`).

### 13. Theorem 5.17, first equation & duplicate (`pro-3theta-repers.tex`, lines 1223 and 1225; `arXiv:2410.13555v1`)

- **Printed statement**: $Rt(1,1,2; 2N) = rP(1,1,2; N) + 2\,rT(1,3,6; N)$ for every non-negative integer $N$.
- **Note**: Expanding $\varphi^2(q)\psi(q^2) = (\varphi(q^4) + 2q\psi(q^8))(X(q^2)X(q^4) + 2q^2\psi(q^6)\psi(q^{12}))$ gives even part $\varphi(q^2)X(q^2)X(q^4) + 2q^2\varphi(q^2)\psi(q^6)\psi(q^{12})$, where the factor $q^2$ shifts the argument of $rT(1,3,6; \cdot)$ to $N - 1$ (line 1225 repeats line 1223 verbatim). At $N = 0$, $Rt(1,1,2; 0) = 1 \neq 3 = rP(1,1,2; 0) + 2\,rT(1,3,6; 0)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm71_L1223` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Rt(1,1,2; 2N) = rP(1,1,2; N) + 2\,rT(1,3,6; N - 1)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm71_eq1` and `Papers.arxiv_2410_13555.aathm71` (`ApplicationsB2.lean`).

### 14. Theorem 5.18, fourth equation (`pro-3theta-repers.tex`, line 1270; `arXiv:2410.13555v1`)

- **Printed statement**: $Rt(3,3,4; 4N + 3) = 2\,T(1,3,3; N) + 2\,rT(6,3,4; N) + 2\,rT(2,3,6; N - 1)$ for every non-negative integer $N$.
- **Note**: In the 4-dissection of $\varphi^2(q^3)\psi(q^4)$, the $(4N + 3)$-branch is $2\psi(q)\psi^2(q^3) + 2\varphi(q^6)\psi(q^3)\psi(q^4) + 2q\varphi(q^2)\psi(q^3)\psi(q^{12})$, so the third summand has third weight $12$ rather than $6$. At $N = 7$, $Rt(3,3,4; 31) = 4 \neq 6 = 2\,T(1,3,3; 7) + 2\,rT(6,3,4; 7) + 2\,rT(2,3,6; 6)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm18_L1270` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Rt(3,3,4; 4N + 3) = 2\,T(1,3,3; N) + 2\,rT(6,3,4; N) + 2\,rT(2,3,12; N - 1)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm18_eq4` and `Papers.arxiv_2410_13555.aathm18` (`ApplicationsB3.lean`).

### 15. Theorem 5.18, seventh equation (`pro-3theta-repers.tex`, line 1273; `arXiv:2410.13555v1`)

- **Printed statement**: $tP(3,1,2; N) = rpg(6,4,1; N) + 2\,rG(12,1,2; N - 2)$ for every non-negative integer $N$.
- **Note**: Expanding $\psi(q^3)X(q)X(q^2) = \varphi(q^6)X(q^4)Y(q) + 2q^2\psi(q^{12})Y(q)Y(q^2)$ produces $\psi(q^{12})Y(q)Y(q^2)$ in the second summand, which counts one triangular and two octagonal numbers ($tG(12,1,2; N - 2)$) rather than one square and two octagonal numbers ($rG(12,1,2; N - 2)$). At $N = 14$, $tP(3,1,2; 14) = 6 \neq 8 = rpg(6,4,1; 14) + 2\,rG(12,1,2; 12)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm18_L1273` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $tP(3,1,2; N) = rpg(6,4,1; N) + 2\,tG(12,1,2; N - 2)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm18_eq7` and `Papers.arxiv_2410_13555.aathm18` (`ApplicationsB3.lean`).

### 16. Theorem 5.18, thirteenth equation (`pro-3theta-repers.tex`, line 1279; `arXiv:2410.13555v1`)

- **Printed statement**: $Rg(2,3,1; 2N + 1) = rG(4,1,4; N - 1) + tpg(2,2,1; N - 1) + 2\,tpg(8,8,1; N - 2)$ for every non-negative integer $N$.
- **Note**: In $\varphi(q^2)\varphi(q^3)Y(q)$, the odd-exponent summand is $q\bigl(q^2\varphi(q^8)Y(q^2)Y(q^8) + \psi(q^4)X(q^4)Y(q^2) + 2q^2\psi(q^{16})X(q^{16})Y(q^2)\bigr)$, so extracting the coefficient of $q^{2N + 1}$ yields argument shifts $N - 1$, $N$, and $N - 1$ rather than $N - 1$, $N - 1$, and $N - 2$. At $N = 0$, $Rg(2,3,1; 1) = 1 \neq 0 = rG(4,1,4; -1) + tpg(2,2,1; -1) + 2\,tpg(8,8,1; -2)$.
- **Counterexample**: `Papers.arxiv_2410_13555.erratum_aathm18_L1279` (`ErrataCounterexamples.lean`).
- **Formalized statement**: $Rg(2,3,1; 2N + 1) = rG(4,1,4; N - 1) + tpg(2,2,1; N) + 2\,tpg(8,8,1; N - 1)$ for all $N \in \mathbb{N}$, proved in `Papers.arxiv_2410_13555.aathm18_eq13` and `Papers.arxiv_2410_13555.aathm18` (`ApplicationsB3.lean`).

## Source & Attribution

- **Title**: *On a product of three theta functions and the number of representations of integers as mixed ternary sums involving squares, triangular, pentagonal and octagonal numbers*
- **Author(s)**: Nasser Abdo Saeed Bulkhali, Gedela Kavya Keerthana, Ranganatha Dasappa
- **Copyright**: Copyright © 2025 Nasser Abdo Saeed Bulkhali, Gedela Kavya Keerthana, Ranganatha Dasappa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13555 (`arXiv:2410.13555v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129676; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, remarks, examples, and corollaries across Sections 1–5 of `pro-3theta-repers.tex` (`arXiv:2410.13555v1`) are formalized and proved in `namespace Papers.arxiv_2410_13555` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved or conditional hypotheses:

1. **Analytic Ramanujan theta functions and preliminary identities (Sections 1–2)**: Complex-analytic definitions of Ramanujan's general theta function $f(a,b)$, its parity-signed companion $f_\delta(a,b)$, and $\varphi(q)$, $\psi(q)$, $f(-q)$, $X(q) = f(q, q^2)$, and $Y(q) = f(q, q^5)$ on the open unit disc $\lVert q \rVert < 1$, Jacobi's triple product identity, Ramanujan's notebook identities (`lemma1`, `l3`, `entry30_i`, `ramIden`, `ramIden_two`), and 2-dissection formulas, connected to formal power series in `ℤ⟦X⟧` and `ℂ⟦X⟧` via `TauCeti.RingTheory.PowerSeries.OpenDisc` and Taylor uniqueness at the origin.
2. **Master product of three theta functions (Sections 1 & 3)**: Explicit $2k$-branch three-piece lattice bijection partitioning $\mathbb{Z}^3$ over $\mathrm{Icc}\ \lfloor (2-k)/2 \rfloor\ \lfloor k/2 \rfloor$, $\mathrm{Icc}\ 1\ \lfloor (k+1)/2 \rfloor$, and $\mathrm{Icc}\ 1\ \lfloor k/2 \rfloor$ ($\times \mathbb{Z}^3$) when $k - r$ is odd ($\gcd(2k, k - r) = 1$), absolute Fubini rearrangement on the punctured open unit disc $0 < \lVert q \rVert < 1$, the general three-theta expansion (`mainThm3`, Theorem 1.1), and all four Section 3 specializations (`cor1`–`cor4`, Corollaries 1–4).
3. **Products of two theta functions (Section 4)**: All eight identities of Corollary 5 (`clp2`) and the general two-theta product expansion (`thm2`, Theorem 4.1), deduced from Section 3 via nonvanishing of $\varphi(q)$ on the open unit disc and complex square-root specialization.
4. **Mixed ternary polygonal representations and non-representability (Sections 1 & 5)**: Exact finite-cardinality definitions (`Set.ncard`) of all 20 ternary representation counts (`r`, `T`, `P`, `G`, `Rt`, `Rp`, `Rg`, `Tp`, `Tg`, `rT`, `rP`, `rG`, `pG`, `tP`, `tG`, `Pg`, `rtp`, `rtg`, `rpg`, `tpg`) over canonical triangular (`Nat.polygonalNumber 3`), generalized pentagonal (`Nat.genPolygonal 5`), and generalized octagonal (`Nat.genPolygonal 8`) numbers, generating-series coefficient equivalences, Gauss's three-triangular-numbers theorem and Sun's / Liouville's / Panaitopol's ternary universality theorems from `GaussLegendre`, all worked dissection theorems (`athm1`–`athm4`, `athm7`–`athm12`), all multi-part dissection families (`aathm3`, `thm_1203`, `aathm71`, `aathm18`), and the 6-part and 10-part non-representability corollaries (`cor_1242`, `intro_nonrep`).

Sixteen typographical statement discrepancies in Section 5 of `arXiv:2410.13555v1` are documented in `## Formalization Notes`, refuted by compiling numerical counterexamples in `ErrataCounterexamples.lean`, and proved in amended form in the Section 5 modules.

## Section-to-Module Mapping

| Module | Paper Sections & Labels | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_13555/Basic.lean` | Sections 1–2, Eqs. `(1.1)`, `(2.1)`–`(2.4)` | `ramanujanF`, `ramanujanFδ`, `phiC`, `psiC`, `fNegC`, `thetaXC`, `thetaYC`, summability, Jacobi triple product, bilateral/unilateral `q`-series, nonvanishing of `phiC` |
| `Papers/arxiv_2410_13555/ThetaIdentities.lean` | Section 2, Lemmas 2.1–2.3, Eqs. `(1.2)`, `(2.5)`–`(2.8)` | Ramanujan theta addition, multiplication, and 2-dissection identities on `ℂ` |
| `Papers/arxiv_2410_13555/SeriesBridge.lean` | Sections 2 & 5 | Formal power series `thetaXPS`, `thetaYPS` in `R⟦X⟧`, open-disc evaluation bridges for `ramanujanPhi`, `ramanujanPsi`, `pentagonalSeries`, `thetaXPS`, `thetaYPS`, and coefficient uniqueness |
| `Papers/arxiv_2410_13555/MainBijection.lean` | Section 3 (proof of Theorem 1.1) | Coprime parity lemmas, signed theta specialization `ramanujanF_eps_eq_delta`, and exact $\mathbb{Z}^3$ lattice equivalence `mainEquiv` |
| `Papers/arxiv_2410_13555/MainTheorem.lean` | Sections 1 & 3, Theorem 1.1, Eq. `(1.3)` | Quadratic exponent factorization, Fubini series rearrangement, and master three-theta product identity `mainThm3` |
| `Papers/arxiv_2410_13555/MainCorollaries.lean` | Section 3, Corollaries 1–4 | Specializations `cor1`, `cor2`, `cor3`, and `cor4` of `mainThm3` |
| `Papers/arxiv_2410_13555/TwoTheta.lean` | Section 4, Corollary 5 & Theorem 4.1 | Eight two-theta product identities (`clp2_eq1`–`clp2_eq8`, `clp2`) and general two-theta expansion `thm2` |
| `Papers/arxiv_2410_13555/Representations.lean` | Sections 1 & 5 | Canonical polygonal values, `repCount`, all 20 ternary representation counts and `ℤ⟦X⟧` generating series, $m$-dissection coefficient extractors, and Gauss/Sun ternary positivity lemmas |
| `Papers/arxiv_2410_13555/ApplicationsA1.lean` | Section 5, Theorems 5.1, 5.4, 5.6, 5.8, Example 5.2, Remarks 5.3, 5.5, 5.7 & Corollaries 6–8 | Dissection identities for `rT(1,1,1)`, `Rt(1,1,4)`, `r(1,1,2)`, `T(1,1,2)`, and `r(1,2,4)`, with Sun's, Liouville's, and Panaitopol's corollaries |
| `Papers/arxiv_2410_13555/ApplicationsA2.lean` | Section 5, Theorems 5.9–5.14 & Corollaries 9–11 | Dissection identities and non-representability corollaries for `G(1,1,2)`, `tG(12,1,1)`, `pG(4,1,1)`, `Rg(3,3,2)`, `Rp(3,3,4)`, and `pG(2,1,1)` |
| `Papers/arxiv_2410_13555/PartBTheta.lean` | Section 5 (generating-series infrastructure) | Formal power series `fQuadPS`, 2-, 3-, 4-, and 5-dissections of $\varphi, \psi, X, Y$, and two-theta product identities in `ℤ⟦X⟧` |
| `Papers/arxiv_2410_13555/ApplicationsB1.lean` | Section 5, Theorem 5.15 | All 35 representation identities `aathm3_eq1`–`aathm3_eq35` and bundled `aathm3` |
| `Papers/arxiv_2410_13555/ApplicationsB2.lean` | Section 5, Theorems 5.16 & 5.17 | All 12 identities `thm_1203_eq1`–`thm_1203_eq12` (`thm_1203`) and all 15 distinct identities `aathm71_eq1`–`aathm71_eq15` (`aathm71`) |
| `Papers/arxiv_2410_13555/ApplicationsB3.lean` | Section 1 (lines 229–236) & Section 5, Corollary 12 & Theorem 5.18 | All 13 identities `aathm18_eq1`–`aathm18_eq13` (`aathm18`), 6-part non-representability `cor_1242`, and 10-form summary `intro_nonrep` |
| `Papers/arxiv_2410_13555/ErrataCounterexamples.lean` | Section 5 formalization notes witnesses | Sixteen compiling numerical counterexamples refuting the unedited printed equations documented in `## Formalization Notes` |
| `Papers/arxiv_2410_13555.lean` | Umbrella module | Re-exports all 15 leaf modules |
