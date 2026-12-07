# Contexto do Projeto: Problema 340 de Erdős (Sequência de Mian–Chowla em Lean 4)

> **Propósito deste documento:** servir como fonte única de verdade (*handoff*) e especificação operacional para o Gemini atuando no **Google Antigravity**. Leia este arquivo integralmente antes de propor planos, criar novos módulos ou refatorar provas.

---

## 1. Visão Geral e Objetivo Matemático

Este projeto formaliza em **Lean 4 (com Mathlib)** resultados rigorosos sobre **conjuntos de Sidon ($B_2$)** e sobre a **sequência gulosa de Mian–Chowla** ($1, 2, 4, 8, 13, 21, 31, 45, \dots$), visando avançar de forma verificada em direção ao **Problema 340 de Erdős**:

1. **Questão principal:** o conjunto de diferenças $A - A$ da sequência de Mian–Chowla tem densidade assintótica positiva?
2. **Questão de crescimento correlata:** quão devagar $a_n$ cresce? Sabe-se trivialmente que $a_n \le \frac{1}{6}n^3 + O(n^2)$ (isto é, $|A \cap [1, N]| \gg N^{1/3}$) e, pelo limite superior geral de conjuntos de Sidon (Erdős–Turán), $a_n \ge (1 - o(1))n^2$. Provar $|A \cap [1, N]| \gg N^{1/2}$ implicaria imediatamente densidade positiva para $A - A$.

### Estado Atual na Escada de Marcos

| Degrau | Meta Matemática | Status no Repositório | Observação Técnica |
| :--- | :--- | :--- | :--- |
| **0** | $a_n \le \frac{1}{6}n^3 + O(n^2)$ | **Verificado (Parte 7A)** | Exato em $\mathbb{N}$: $6(a_n - a_0 - n) \le (n+1)n(n-1)$. |
| **1** | $a_n \le \left(\frac{1}{6} - c\right)n^3$ com $c > 0$ explícito | **Concluído (Parte 7C-2)** | $c = \frac{1}{4\,000\,000}$ para todo $n \ge 100\,000$. |
| **2** | $a_n = o(n^3)$ | **Em aberto (próximo alvo teórico)** | Exige forçar $|\text{Overshoot}(n)| + \text{Excess}(n) = (\frac{1}{6} - o(1))n^3$. |
| **3** | $a_n \ll n^3 / \log n$ | **Em aberto** | Ganho logarítmico tipo Ajtai–Komlós–Szemerédi para a regra gulosa. |
| **4** | $a_n \ll n^{3-\delta}$ (quebra de expoente) | **Em aberto** | Exige correlação aditiva forte nas colisões $a_j + a_\ell - a_i$. |
| **5** | Problema 340 completo ($A - A$ com densidade positiva / regime $N^{1/2-\varepsilon}$) | **Em aberto** | Barreira principal da combinatória aditiva. |

**Política de honestidade científica:** nunca superestimar o alcance de melhorias de constante no regime cúbico. Otimizar a constante $c$ dentro de $O(n^3)$ é útil e certificável, mas **não** cruza o abismo de expoente rumo a $o(n^3)$ ou $n^{3-\delta}$ sem atacar diretamente a multiplicidade de colisões (`causalExcess`) e o acoplamento com a estrutura aditiva de $A$.

---

## 2. Inventário Completo dos Módulos (Partes 6A até 7C-2)

Atualmente, os módulos foram desenvolvidos como arquivos **autônomos** (para validação rápida isolada), todos sob o namespace `SidonLower`, obedecendo estritamente à regra de **zero `sorry`** e apenas os três axiomas padrão do Lean (`propext`, `Classical.choice`, `Quot.sound`).

### Bloco I — Teoria Estática de Conjuntos de Sidon (Partes 6A–6H)

| Parte | Escopo Matemático | Teoremas / Definições Chave | Status |
| :--- | :--- | :--- | :--- |
| **6A** | Bloqueio por 2º momento no regime $c < 3/2$ | `IsSidonSet`, `posDiffs`, `fiberCount`, `sidon_blocking_bound`, `sidon_blocking_div_bound` | Verificado |
| **6B–6C** | Identidade de janela deslizante (Fejér), Deserto $L^2$ em duas zonas, bloqueio de Fejér e piso quantitativo de Erdős–Turán | `winCount`, `sidon_sliding_window_fejer`, `sidon_l2_desert_real`, `sidon_fejer_blocking_real`, `sidon_fejer_blocking_opt` | Verificado |
| **6D** | Cota-mestra de Fourier e supressão harmônica | Motor espectral para conjuntos de Sidon finitos | Verificado |
| **6E** | Anatomia de conjuntos de diferença de Singer e Singer perfurado | Estrutura extremal no regime $N \approx n^2$ | Verificado |
| **6F–6G** | Gap variacional em $[1, 2)$ e refino exato por paridade em $c = 3/2$ | Análise da barreira de bloqueio em torno de $c = 3/2$ | Verificado |
| **6H** | Ponte discreta de Parseval / ortogonalidade DFT | Identidade de energia no domínio de frequência | Verificado |

### Bloco II — Dinâmica Causal Gulosa de Mian–Chowla (Partes 7A–7C-2)

| Parte | Escopo Matemático | Teoremas / Definições Chave | Status |
| :--- | :--- | :--- | :--- |
| **7A** | Axioma causal guloso, testemunha de 3 termos (colisões de ponto médio $2y = q+r$ são impossíveis pois $y > \max A_k$), cobertura global e cota cúbica clássica exata | `seqPrefix`, `IsGreedySidon`, `greedy_skipped_witness`, `greedy_skipped_mem_sum_posDiffs`, `greedy_global_skipped_witness`, `orderedPairs`, `orderedTriples`, `greedy_gap_le_cubic`, `greedy_cubic_upper_bound` | Verificado |
| **7B** | Contabilidade causal exata, trava de passo, bloco de *overshoot*, compressão por casa dos pombos e cobertura da cauda superior | `tripleVal`, `skippedSet`, `activeTriples`, `overshootTriples`, `causalMult`, `causalExcess`, `tripleVal_ne_term`, `greedy_exact_accounting`, `greedy_doubling_step_bound`, `greedy_overshoot_block_bound`, `greedy_cubic_saving_of_overshoot`, `greedy_compression_excess_bound`, `greedy_cubic_compression_bound`, `greedy_upper_tail_bound` | Verificado |
| **7C-1** | Cobertura da cauda superior com corte duplo ($u_0$ e $w_0$), cotas cúbicas inferiores incondicionais e maximização algébrica do trapézio | `tailThresh`, `lowCut`, `midCut`, `card_upper_trapezoid`, `greedy_lowCut_cubic_lb`, `greedy_midCut_cubic_lb`, `greedy_refined_upper_tail`, `trapezoid_max_real` | Verificado |
| **7C-2** | Melhoria estrita e explícita abaixo do teto clássico $\frac{1}{6}n^3$ combinando 7B + 7C-1 | `greedy_sub_sixth_cubic_real`, `greedy_sub_sixth_cubic_nat`, `greedy_sub_sixth_cubic_asymptotic` | Código final pronto (validar com `lake env lean` no Passo 0) |

### Fórmulas Centrais Já Formalizadas

1. **Identidade Causal Exata (7B — `greedy_exact_accounting`):**
   $$6(a_n - a_0 - n) + 6\,|\text{Overshoot}(n)| + 6\,\text{Excess}(n) = (n+1)n(n-1),$$
   onde $\text{Excess}(n) = \sum_{y \in \text{Skipped}(n)} (m(y) - 1)$ e nenhuma tripla ordenada $(i, j, \ell)$ ($i < j \le \ell < n$) pode acertar qualquer termo $a_m$ (`tripleVal_ne_term`).
2. **Economia por Overshoot (7B — `greedy_cubic_saving_of_overshoot`):**
   Se $m < k$ e $a_n + a_m < 2 a_k$, então
   $$6(a_n - a_0 - n) + 3(m+1)(n-k)(n-k+1) \le (n+1)n(n-1).$$
3. **Compressão (7B — `greedy_cubic_compression_bound`):**
   Para todo $1 \le r \le n$,
   $$6(a_n - a_0 - n) + (r+1)r(r-1) \le (n+1)n(n-1) + 12(a_{r-1} - a_0).$$
4. **Cobertura da Cauda Superior com Corte Duplo (7C-1 — `greedy_refined_upper_tail`):**
   Com $L_0 = \lfloor (3(a_k - a_0) + 1)/2 \rfloor$, $u_0 = \text{lowCut}(a, k)$ e $w_0 = \text{midCut}(a, k)$,
   $$6\big(a_n - (a_0 + L_0) - 1 - n\big) + (k+1)k(k-1) \le (n+1)n(n-1) + 3\,u_0(k - w_0)(k + w_0 - 2u_0 + 1).$$
5. **Teto Sub-$\frac{1}{6}$ Explícito (7C-2 — `greedy_sub_sixth_cubic_real` / `_nat`):**
   Para toda sequência `IsGreedySidon a` e todo $n \ge 100\,000$,
   $$a_n - a_0 \le \left(\frac{1}{6} - \frac{1}{4\,000\,000}\right) n^3 \quad \Longleftrightarrow \quad 12\,000\,000\,(a_n - a_0) \le 1\,999\,997\,n^3.$$

---

## 3. Planos Futuros (Roadmap em Fases)

### Fase 8 — Consolidação de Engenharia (Prioridade Imediata no Antigravity)
Agora que o desenvolvimento saiu do editor web e migrou para ambiente local com Antigravity, o primeiro passo é eliminar duplicações entre os arquivos 6A–7C-2 e criar uma biblioteca Lake limpa:

1. **Passo 0 (Sanity Check):** rodar `lake env lean` sobre o arquivo da Parte 7C-2 (e todos os `.lean` atuais) confirmando zero erros, zero avisos e `#print axioms` limpo.
2. **Estrutura sugerida de módulos:**
   ```text
   Erdos340/
   ├── Core/
   │   ├── Basic.lean          -- IsSidonSet, posDiffs, sidon_sub_inj, two_mul_card_posDiffs
   │   ├── Combinatorics.lean  -- card_filter_add_not, orderedPairs, orderedTriples, card_pairs_le, card_upper_trapezoid
   │   └── Inequalities.lean   -- sq_sum_le_card_mul_sum_sq_{int,real}, pow_three helpers, trapezoid_max_real
   ├── Static/
   │   ├── Blocking.lean       -- Parte 6A
   │   ├── FejerDesert.lean    -- Partes 6B–6C
   │   ├── Fourier.lean        -- Parte 6D
   │   ├── Singer.lean         -- Parte 6E
   │   ├── Variational.lean    -- Partes 6F–6G
   │   └── Parseval.lean       -- Parte 6H
   ├── Greedy/
   │   ├── Axiom.lean          -- Parte 7A (IsGreedySidon + cota cúbica clássica)
   │   ├── MianChowla.lean     -- Construção recursiva concreta de Mian–Chowla + prova de que satisfaz IsGreedySidon
   │   ├── Accounting.lean     -- Parte 7B (identidade exata, overshoot, compressão, upper tail)
   │   ├── DualCut.lean        -- Parte 7C-1
   │   └── SubSixthBound.lean  -- Parte 7C-2
   └── Erdos340.lean           -- Arquivo raiz importando tudo
   ```
3. **Instância Concreta (`Greedy/MianChowla.lean`):** hoje `IsGreedySidon` é abstrato. Formalizar a definição computável da sequência de Mian–Chowla ($a_0 = 1$, $a_{k+1} = \min \{y > a_k : \text{IsSidonSet}(\text{insert } y\ A_k)\}$) e provar `mianChowla_isGreedySidon : IsGreedySidon mianChowla` conecta imediatamente todos os teoremas da Parte 7 à sequência clássica.

### Fase 9 — Aperto Quantitativo da Constante Cúbica (Curto Prazo)
* Otimizar a escolha de $(k, m)$ e o limiar de compressão em 7C-2 (com auxílio de script Python para busca de parâmetros antes de formalizar).
* Generalizar o corte duplo da 7C-1 para $M$ cortes ou discretização por faixas de $a_j / a_k$, buscando reduzir o coeficiente assintótico de $\frac{1}{6} - 2{,}5 \times 10^{-7}$ para a faixa de $\le 0{,}16$ ou menor (avaliar custo-benefício antes de investir muito esforço, pois isso ainda permanece no Degrau 1).

### Fase 10 — Atacar o Gargalo Real: `causalExcess` e Ponte 6 $\times$ 7 (Médio/Longo Prazo)
O verdadeiro obstáculo para chegar ao Degrau 2 ($a_n = o(n^3)$) é que **ainda não forçamos multiplicidade média crescente** $m(y) \to \infty$ nos inteiros pulados. Caminhos de investigação prioritários:

1. **Acoplamento Causal + Janela Deslizante / Segundo Momento (7A/7B $\leftrightarrow$ 6A/6B):**
   * Usar `greedy_skipped_mem_sum_posDiffs` (todo inteiro pulado $y \in (a_k, a_{k+1})$ pertence a $A_k + (A_k - A_k)^+$).
   * Estimar o segundo momento de `causalMult`: $\sum_y m(y)^2$ conta soluções de $a_{j_1} + a_{\ell_1} - a_{i_1} = a_{j_2} + a_{\ell_2} - a_{i_2}$, isto é, a **energia aditiva de ordem 3** $E_3(A_n)$!
   * Conectar $E_3(A_n)$ via Cauchy–Schwarz diretamente ao tamanho de `skippedSet`:
     $$|\text{Skipped}(n)| \ge \frac{|\text{ActiveTriples}(n)|^2}{\sum_y m(y)^2} \quad \text{e inversamente} \quad \text{Excess}(n) \text{ cresce sempre que } \sum_y m(y)^2 \text{ é grande.}$$
2. **Acoplamento com Fourier / Parseval (6D + 6H):**
   * Expressar $\sum_y m(y)^2$ por $\int |\hat{1}_A(\theta)|^6\,d\theta$ (ou soma discreta DFT via 6H) e usar a propriedade de Sidon ($\int |\hat{1}_A(\theta)|^4\,d\theta = 2n^2 - n$) junto com restrições de suporte em $[0, a_n]$.
3. **Efeito de Agrupamento / Caixas de Diferenças Pequenas:**
   * Investigar via Python onde ocorrem as maiores concentrações de `causalMult a n y` na sequência de Mian–Chowla real (ex.: $n = 500, 1000, 2000$): quais valores de $y$ têm $m(y) \gg 1$ e se existe um subconjunto estruturado de colisões múltiplas certificável deterministicamente.

### Fase 11 — Laboratório Experimental em Python (Apoio à Descoberta)
Criar uma pasta `scripts/` (fora do build do Lake) para:
* Gerar termos de Mian–Chowla rapidamente e medir numericamente `Overshoot(n)`, `Excess(n)`, histograma de `causalMult`, e a razão $\frac{a_n}{n^3}$.
* Testar otimizações de parâmetros e conjecturas intermediárias **antes** de gastar tempo formalizando em Lean 4.

---

## 4. Regras de Engenharia e Armadilhas Conhecidas (Lean 4 / Mathlib)

Estas lições foram descobertas na prática durante a formalização de 6A–7C-2 e devem ser respeitadas para evitar ciclos perdidos:

1. **Zero `sorry` e auditoria obrigatória de axiomas:**
   * Toda definição/teorema concluído deve compilar sem `sorry` e passar por `#print axioms <nome>`, exibindo apenas `[propext, Classical.choice, Quot.sound]`.
2. **Desempenho do Build (`lake`):**
   * **Nunca** manter o repositório dentro de pastas sincronizadas em tempo real (como OneDrive), pois locks de arquivo travam e corrompem/lentificam `lake build` sobre o cache do Mathlib. Trabalhar em diretório local puro (ex.: `C:\dev\erdos-340` ou ambiente Linux).
   * Para iteração rápida em um único arquivo, usar `lake env lean caminho/Arquivo.lean` em vez de `lake build` completo.
   * Garantir `lake exe cache get` (se usando Mathlib pré-compilado) para não recompilar Mathlib do zero.
3. **Peculiaridades de táticas e APIs do Mathlib atual:**
   * **`Int.cast_le`:** o argumento explícito do tipo alvo é `(R := ℝ)`, **não** `(α := ℝ)`. Já para `Nat.cast_le`, funciona `(α := ℝ)` ou inferência direta.
   * **`push_neg` depreciado:** preferir `push Not` ou `lt_of_not_ge` em provas por contradição.
   * **`omega` com `let` e tuplas:** `omega` trata expressões ligadas por `let` (ex.: `S.card` vs `(image ...).card`) e projeções não reduzidas `(i, j, l).2.1` como átomos diferentes. Sempre usar `set`, `change ... at h`, `dsimp only` ou extrair hipóteses intermediárias (`have hj_ge : u0 ≤ j := by omega`) antes de chamar `omega`.
   * **`field_simp; ring`:** pode gerar erro `No goals to be solved` se `field_simp` fechar o objetivo sozinho. Preferir `calc` explícito com `div_mul_cancel₀` (mais rápido e resiliente entre versões do Mathlib).
   * **Lemas *version-proof*:** manter `card_filter_add_not` e `sq_sum_le_card_mul_sum_sq_{int,real}` em `Core/` para não depender de nomes instáveis de Cauchy–Schwarz no Mathlib.
   * **Dividir provas grandes:** quando uma prova passar de ~150 linhas ou misturar combinatória em `ℕ` com análise em `ℝ`, quebrar em dois módulos (como feito em `7C-1` e `7C-2`).

---

## 5. Protocolo de Trabalho para o Gemini no Antigravity

Ao receber tarefas sobre este repositório no Antigravity, siga este fluxo:

1. **Planejar antes de editar (`/plan`):** para qualquer refatoração de múltiplos arquivos ou nova etapa matemática (Fases 8–11), apresente primeiro um plano curto listando arquivos a tocar, assinaturas exatas dos lemas e estratégia de prova.
2. **Explorar o repositório real primeiro:** antes de assumir nomes de arquivos ou imports, inspecione a árvore do projeto e o `lakefile.lean` / `lakefile.toml` e `lean-toolchain`.
3. **Ciclo curto de verificação:** edite um módulo ou um lema por vez e rode `lake env lean <arquivo>` imediatamente para corrigir erros antes de empilhar código.
4. **Preservar os teoremas já provados:** ao unificar 6A–7C-2 no projeto Lake, não enfraquecer enunciados nem introduzir axiomas extras. Manter testes de regressão com `#print axioms` em um arquivo `VerifyAxioms.lean`.
5. **Distinguir rigorosamente prova de heurística:** ao explorar caminhos novos (especialmente Fase 10 — `causalExcess`, energia $E_3$, Fourier), testar primeiro a viabilidade matemática (ou numérica em Python) antes de tentar formalizar em Lean uma desigualdade que pode ser falsa.