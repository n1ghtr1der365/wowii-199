# Proofs & Structural Theorems for WOWII Conjecture 199

**Conjecture (WOWII #199):** Let $G$ be a finite simple connected graph with $|V(G)| \ge 2$ and $\mathrm{tree}(G) \le \kappa(G) + 2$. Then $G$ has a Hamiltonian path.

---

## 1. The $\kappa(G) = 1$ Case

**Theorem 1.** Every connected graph $G$ with $\mathrm{tree}(G) \le 3$ has a Hamiltonian path.

**Proof.** $\mathrm{tree}(G) \le 3$ means $G$ is $(P_4, K_{1,3})$-free. We claim $\alpha(G) \le 2$. Suppose for contradiction $\{x, y, z\}$ is an independent set of size $3$. Since $G$ is connected and $P_4$-free, $\mathrm{diam}(G) \le 2$, so $x$ and $y$ share a common neighbor $u$. Since $G$ is $K_{1,3}$-free, $u \not\sim z$. Let $z - w - a$ be a shortest path from $z$ to $\{u, x, y\}$ (length $2$ since $\mathrm{diam}(G) \le 2$).
- If $w$ is adjacent to both $x$ and $y$, then $\{w, x, y, z\}$ is an induced $K_{1,3}$.
- Otherwise, by symmetry $w \not\sim y$: if $w \sim u$ then $z - w - u - y$ is an induced $P_4$; if $w \not\sim u$ then $w \sim x$ and $z - w - x - u$ is an induced $P_4$.

In all cases we obtain an induced tree of order $4$, contradiction. Thus $\alpha(G) \le 2 = \kappa(G) + 1$, so by Chvátal–Erdős (1972) $G$ has a Hamiltonian path. $\square$

---

## 2. Scattering Bound $c(G - S) \le |S| + 1$ (No Cutset Bottlenecks)

All three theorems below are stated for an independent set $A$ of size $r + 2$ with $N(A) \subseteq S$, and **extend verbatim to arbitrary components $D_1, \dots, D_{r+2}$ of $G - S$** (proving the traceability necessary condition $c(G - S) \le |S| + 1$, i.e. scattering number $s(G) \le 1$):
- Replacing each $x \in A$ by a component $D_x$ of $G - S$ preserves $d_u := |\{x : N(u) \cap D_x \ne \emptyset\}| \le k + 1$ (pick one neighbor of $u$ in each $D_x$ for an induced star) and $|N_{\mathcal{D}}(u) \triangle N_{\mathcal{D}}(v)| \le k$ for $uv \in E(S)$ (induced double-star).
- For Type 2 ($uv \notin E$, $D_0 \in N_{\mathcal{D}}(u) \cap N_{\mathcal{D}}(v)$), replacing $x \in D_0$ by a shortest path from $u$ to $v$ through $D_0$ only increases the tree order, preserving $|N_{\mathcal{D}}(u) \triangle N_{\mathcal{D}}(v)| \le k - 1$.
- For Type 3 in Theorem 2b, maximality of $a$ and minimality of $b$ guarantee that the subpath of $Q$ between $x_a$ and $x_b$ never enters any component in $(N_{\mathcal{D}}(u) \setminus N_{\mathcal{D}}(x_a)) \cup (N_{\mathcal{D}}(v) \setminus N_{\mathcal{D}}(x_b))$.
- In Theorem 2c, each component $D_j$ of $G - S$ either has $N(D_j) \subseteq Z$ or meets a unique $S'$-component $C_i$ of $G - Z$, and any shortest path $P_1$ from $S_i$ to $z$ entering $D \in \mathcal{D}_i$ must exit $D$ directly to $z$ (so $D \in N_{\mathcal{D}}(z)$ is excluded from the attached leaf set).

### 2a. Clique-Cutset Scattering Bound (All $k \ge 1$)

**Theorem 2.** Let $G$ be a $k$-connected graph with $\mathrm{tree}(G) \le k + 2$. There cannot exist a clique $S \subseteq V(G)$ of size $r$ and an independent set $A \subseteq V(G) \setminus S$ of size $r + 2$ with $N(A) \subseteq S$.

**Proof.** Suppose such $(S, A)$ exists. Every $x \in A$ has $c_x := |N_S(x)| \ge k$, and every $u \in S$ has $d_u := |N_A(u)| \le k + 1$ (otherwise $\{u\} \cup N_A(u)$ is an induced star of order $\ge k + 3$). Counting edges between $S$ and $A$:
$$(r + 2)k \le \sum_{x \in A} c_x = \sum_{u \in S} d_u \le r(k + 1) \implies r \ge 2k.$$
The total degree slack is $\Delta = r(k + 1) - (r + 2)k = r - 2k$, so every $x \in A$ satisfies $k \le c_x \le k + \Delta = r - k$, whence $c_x(r - c_x) \ge k(r - k)$. Summing symmetric differences over all $\binom{r}{2}$ edges $uv$ in the clique $S$:
$$\frac{1}{\binom{r}{2}} \sum_{u < v \in S} |N_A(u) \triangle N_A(v)| = \frac{1}{\binom{r}{2}} \sum_{x \in A} c_x(r - c_x) \ge \frac{2(r + 2)k(r - k)}{r(r - 1)}.$$
Since $r \ge 2k$, we have $2(r - k) \ge r$, so the RHS is at least $k \cdot \frac{r + 2}{r - 1} > k$. Thus some edge $uv \in E(S)$ satisfies $|N_A(u) \triangle N_A(v)| \ge k + 1$, yielding an induced double-star $\{u, v\} \cup (N_A(u) \triangle N_A(v))$ of order $\ge k + 3$, contradiction. $\square$

### 2b. Extension to Arbitrary Non-Clique Cutsets ($r \le 2k + 3$, All $k \ge 1$)

**Theorem 2b.** Let $G$ be a $k$-connected graph ($k \ge 1$) with $\mathrm{tree}(G) \le k + 2$. There cannot exist **any** (not necessarily clique) vertex cut $S \subseteq V(G)$ of size $r \le 2k + 3$ and an independent set $A \subseteq V(G) \setminus S$ of size $r + 2$ with $N(A) \subseteq S$.

**Proof.** As in Theorem 2, $r \ge 2k$, $\epsilon_u := k + 1 - d_u \ge 0$ satisfies $\sum_{u \in S} \epsilon_u \le r - 2k$, and $\sum_{u < v \in S} |N_A(u) \triangle N_A(v)| \ge (r + 2)k(r - k)$. Classify pairs $(u, v)$ in $S$:
- **Type 1 ($uv \in E$):** $|N_A(u) \triangle N_A(v)| \le k$ (double-star).
- **Type 2 ($uv \notin E$, $N_A(u) \cap N_A(v) \ne \emptyset$):** picking $x \in N_A(u) \cap N_A(v)$ gives an induced tree $\{u, v, x\} \cup (N_A(u) \triangle N_A(v))$, so $|N_A(u) \triangle N_A(v)| \le k - 1$.
- **Type 3 ($uv \notin E$, $N_A(u) \cap N_A(v) = \emptyset$):** Let $Q$ be a shortest path in $G$ from $u$ to $v$, and let $u = x_0, x_1, \dots, x_p = v$ be its vertices in $S$. Every consecutive pair $(x_i, x_{i+1})$ satisfies $|N_A(x_i) \triangle N_A(x_{i+1})| \le k$. Let $a$ be the largest index with $N_A(x_a) \cap N_A(u) \ne \emptyset$. If $N_A(x_a) \cap N_A(v) \ne \emptyset$, summing the disjoint intersections of $N_A(x_a)$ with $N_A(u)$ and $N_A(v)$ yields $d_u + d_v \le 2k$. Otherwise let $b > a$ be the smallest index with $N_A(x_b) \cap N_A(v) \ne \emptyset$.
  - If $b = a + 1$: letting $c = |N_A(x_a) \cap N_A(x_b)| \ge (d_{x_a} + d_{x_b} - k)/2$ (disjoint from $N_A(u) \cup N_A(v)$), the induced tree formed by the induced path $u - (y?) - x_a - \dots - x_b - (z?) - v$ (with $y \in N_A(u) \cap N_A(x_a)$, $z \in N_A(v) \cap N_A(x_b)$ if needed) plus private leaves $(N_A(u) \setminus N_A(x_a)) \cup (N_A(v) \setminus N_A(x_b))$ has order $\ge 4 + d_u + d_v - d_{x_a} - d_{x_b} + 2c \ge 4 + d_u + d_v - k$, forcing $d_u + d_v \le 2k - 2$.
  - If $b \ge a + 2$: letting $c_1 = |N_A(x_a) \cap N_A(x_{a+1})|$ and $c_2 = |N_A(x_{b-1}) \cap N_A(x_b)|$ (disjoint from $N_A(u)$ and $N_A(v)$ respectively), the same induced tree has order $\ge 5 + d_u + d_v - k + \frac{1}{2}(\epsilon_{x_a} + \epsilon_{x_b} - \epsilon_{x_{a+1}} - \epsilon_{x_{b-1}})$. Since $r \le 2k + 3$, $\sum_{w \in S} \epsilon_w \le 3$, so $\epsilon_{x_{a+1}} + \epsilon_{x_{b-1}} \le 3$, giving $d_u + d_v \le 2k - 1$.

Thus **every** Type-3 pair satisfies $d_u + d_v \le 2k$, i.e. $\epsilon_u + \epsilon_v \ge 2$, and contributes at most $+k$ above $k$ to $\sum |N_A(u) \triangle N_A(v)|$. Letting $m_1 = |\{u : \epsilon_u = 1\}|$ and $m_2 = |\{u : \epsilon_u \ge 2\}|$, we have $m_1 + 2m_2 \le r - 2k$, so the number of Type-3 pairs is at most $t_3 \le \binom{m_1}{2} + m_2(r - 1)$. As a convex function of $m_2 \in [0, (r-2k)/2]$, this is maximized at the endpoints:
- At $m_2 = 0$: $\binom{r}{2} + \binom{r-2k}{2} = (r+2)(r-k) - \big((k+3)r - 2k^2 - 3k\big) \le (r+2)(r-k) - 3k$.
- At $m_1 = 0$: $\binom{r}{2} + \frac{r-2k}{2}(r-1) = (r+2)(r-k) - 3(r - k) \le (r+2)(r-k) - 3k$.

In both cases $\sum_{u < v} |N_A(u) \triangle N_A(v)| \le k\big(\binom{r}{2} + t_3\big) \le k(r+2)(r-k) - 3k^2 < (r+2)k(r-k)$, contradiction. $\square$

### 2c. Full General-$k$ Scattering Bound (All $k \ge 1$, All Vertex Cuts $S$)

**Theorem 2c (Full Scattering Bound).** Let $G$ be a $k$-connected finite simple graph ($k \ge 1$) with $\mathrm{tree}(G) \le k + 2$. Then for **every** vertex cut $S \subseteq V(G)$, the number of connected components of $G - S$ satisfies
$$c(G - S) \le |S| + 1.$$
(Equivalently, the scattering number satisfies $s(G) \le 1$, establishing the exact necessary cutset condition for traceability for all $k \ge 1$.)

**Proof.** Suppose for contradiction that there exists a vertex cut $S \subseteq V(G)$ of size $r := |S|$ such that $G - S$ has at least $r + 2$ components, and let $\mathcal{D} = \{D_1, \dots, D_{r+2}\}$ be $r + 2$ distinct components of $G - S$. As in Theorem 2a/2b, $d_u := |N_{\mathcal{D}}(u)| \le k + 1$, $c_D := |N_S(D)| \ge k$, $r \ge 2k$, $\epsilon_u := k + 1 - d_u \ge 0$ satisfies $\sum_{u \in S} \epsilon_u \le r - 2k$, and $\sum_{u < v \in S} |N_{\mathcal{D}}(u) \triangle N_{\mathcal{D}}(v)| \ge (r + 2)k(r - k)$.

Define the high-deficit set $Z := \{w \in S : d_w \le k - 1\}$ and $S' := S \setminus Z$ (every $u \in S'$ has $d_u \in \{k, k + 1\}$, i.e. $\epsilon_u \in \{0, 1\}$). Let $C_1, \dots, C_m$ be the connected components of $G - Z$ that intersect $S'$, and set $S_i := C_i \cap S'$, $\mathcal{D}_i := \{D \in \mathcal{D} : D \subseteq C_i\}$, and $Z_i := N_Z(C_i) = \{z \in Z : N(z) \cap C_i \ne \emptyset\}$. Since every $D \in \mathcal{D}$ with a neighbor in $S_i$ is connected in $G - Z$, we have $N_{\mathcal{D}}(u) \subseteq \mathcal{D}_i$ for all $u \in S_i$, and $\mathcal{D}_1, \dots, \mathcal{D}_m$ are pairwise disjoint.

1. **$m \ge 2$:** If $m = 0$, then $S = Z$, giving $\sum_{u \in S} d_u \le r(k - 1) < (r + 2)k$, impossible. If $m = 1$, then $S' \subseteq C_1$, so every Type-3 pair $(u, v)$ in $S'$ ($uv \notin E$, $N_{\mathcal{D}}(u) \cap N_{\mathcal{D}}(v) = \emptyset$) has a shortest path $Q$ inside $C_1 \subseteq G - Z$ whose $S$-vertices $u = x_0, x_1, \dots, x_p = v$ all lie in $S'$ ($\epsilon_{x_l} \le 1$). Consecutive pairs $(x_l, x_{l+1})$ satisfy $|N_{\mathcal{D}}(x_l) \triangle N_{\mathcal{D}}(x_{l+1})| \le k$ (Type 1 if $x_l x_{l+1} \in E$, or shortest path through a single component $D^*$ of $G - S$ giving $\le k - 1$ otherwise), so $|N_{\mathcal{D}}(x_l) \cap N_{\mathcal{D}}(x_{l+1})| \ge k/2 > 0$, ensuring $1 \le a$ and $b \le p - 1$ in Theorem 2b's proof. Since $\epsilon_{x_{a+1}} + \epsilon_{x_{b-1}} \le 2$, Theorem 2b's induced-tree bound gives $d_u + d_v \le 2k$ ($\epsilon_u + \epsilon_v \ge 2$) for every Type-3 pair in $S'$. Counting all Type-3 pairs in $S$ (including those meeting $Z$) yields $t_3 \le \binom{m_1}{2} + m_2(r - 1)$, giving the exact $3k^2 > 0$ contradiction of Theorem 2b. Thus $m \ge 2$.

2. **$Z_1, \dots, Z_m$ are pairwise disjoint:** Suppose $z \in Z_i \cap Z_j$ ($i \ne j$). Let $P_1$ be a shortest path in $C_i \cup \{z\}$ from $S_i$ to $z$ (starting at $u_1 \in S_i$), and $P_2$ a shortest path in $C_j \cup \{z\}$ from $S_j$ to $z$ (starting at $u_2 \in S_j$). By minimality of $P_1$, no vertex of $P_1 \setminus \{u_1\}$ lies in $S_i$; if $P_1$ has length $\ge 2$, all its internal vertices lie in a single component $D^*$ of $G - S$ adjacent to $z$, so no component in $N_{\mathcal{D}_i}(u_1) \setminus N_{\mathcal{D}}(z)$ has any edge to $P_1 \setminus \{u_1\}$ (and symmetrically for $P_2$). Thus $P_1 \cup P_2$ is an induced path of order $\ge 3$, and attaching one neighbor of $u_1$ in each $D \in N_{\mathcal{D}_i}(u_1) \setminus N_{\mathcal{D}}(z)$ and one neighbor of $u_2$ in each $D \in N_{\mathcal{D}_j}(u_2) \setminus N_{\mathcal{D}}(z)$ produces an induced tree of order at least
   $$3 + d_{u_1} + d_{u_2} - d_z \ge 3 + 2k - (k - 1) = k + 4 > k + 2,$$
   contradiction. Hence $Z_1, \dots, Z_m$ are pairwise disjoint (and non-empty since $G$ is connected).

3. **Two Complementary Induced Trees on a Shortest Bridge $Q^*$:** Since $G$ is connected and $m \ge 2$, let $Q^* = z_1 - w_1 - \dots - w_s - z_2$ ($s \ge 0$) be a shortest path in $G$ between $Z_i$ and $Z_j$ over all $i \ne j$. By (2), $z_1 \ne z_2$ ($|V(Q^*)| = s + 2 \ge 2$). By minimality of $Q^*$, no internal vertex $w_1, \dots, w_s$ lies in $\bigcup_{l=1}^m Z_l$; nor can any $w_t$ lie in any $C_l$ (a maximal contiguous subpath of $w_1, \dots, w_s$ inside $C_l$ would have both boundary neighbors on $Q^*$ in $Z_l$, forcing $z_1, z_2 \in Z_l$, contradicting $i \ne j$). Hence no internal vertex of $Q^*$ has any neighbor in $C_i \cup C_j$.
   - **Tree $T^*$:** Picking one neighbor of $z_1$ in each $D \in N_{\mathcal{D}_i}(z_1)$ and one neighbor of $z_2$ in each $D \in N_{\mathcal{D}_j}(z_2)$ and attaching them to $Q^*$ yields an induced tree $T^*$ of order
     $$|V(T^*)| = (2 + s) + |N_{\mathcal{D}_i}(z_1)| + |N_{\mathcal{D}_j}(z_2)| \le k + 2.$$
   - **Tree $T$:** Attaching shortest paths $P_1$ (from $u_1 \in S_i$ to $z_1$ in $C_i \cup \{z_1\}$) and $P_2$ (from $u_2 \in S_j$ to $z_2$ in $C_j \cup \{z_2\}$) yields an induced path $P_1 \cup Q^* \cup P_2$ of order $\ge 4 + s$. Attaching one neighbor of $u_1$ in each $D \in N_{\mathcal{D}_i}(u_1) \setminus N_{\mathcal{D}_i}(z_1)$ and one neighbor of $u_2$ in each $D \in N_{\mathcal{D}_j}(u_2) \setminus N_{\mathcal{D}_j}(z_2)$ yields an induced tree $T$ of order
     $$|V(T)| \ge (4 + s) + \big(d_{u_1} - |N_{\mathcal{D}_i}(z_1)|\big) + \big(d_{u_2} - |N_{\mathcal{D}_j}(z_2)|\big) \ge (4 + s) + 2k - |N_{\mathcal{D}_i}(z_1)| - |N_{\mathcal{D}_j}(z_2)| \le k + 2.$$

   Adding the two inequalities cancels $|N_{\mathcal{D}_i}(z_1)| + |N_{\mathcal{D}_j}(z_2)|$ and gives
   $$(2 + s) + (4 + s) + 2k \le 2(k + 2) \implies 6 + 2s \le 4,$$
   contradiction. $\square$

### 2d. Weighted Clique-Cutset Bound (All $k \ge 2$)

**Theorem 2d.** Let $G$ be a $k$-connected graph ($k \ge 2$) with $\mathrm{tree}(G) \le k + 2$. For **every** clique $S \subseteq V(G)$ and **every** independent set $A \subseteq V(G) \setminus S$:
$$2|S| + e(A, V(G) \setminus S) \ge 2|A| - 2.$$
*(When $e(A, V(G) \setminus S) = 0$, this recovers Theorem 2a; for split graphs $G = (K, I)$, it implies via Max-Flow Min-Cut that the bipartite graph $(K, I)$ always admits a degree-$\le 2$ subgraph $H$ covering $I$ with at most $2$ vertices of $I$ of degree $1$, and every longest path $P$ satisfies $K \subseteq V(P)$.)*

**Proof.** Suppose for contradiction that $2r + e_{\mathrm{out}} \le 2a - 3$, where $r := |S|$, $a := |A|$, and $e_{\mathrm{out}} := e(A, V(G) \setminus S)$. Then $a - r \ge \lceil (e_{\mathrm{out}} + 3)/2 \rceil$. Counting edges between $S$ and $A$: $k a - e_{\mathrm{out}} \le e(S, A) \le r(k + 1)$, so $q := k(a - r) - e_{\mathrm{out}}$ satisfies $\Delta := r - q \ge 0$ and $r \ge q$.
- For all $k \ge 2$ and $e_{\mathrm{out}} \ge 0$, direct check gives $q \ge 2k - 1$, with $q = 2k - 1$ only when $e_{\mathrm{out}} = 1$ (or $k = 2$ and $e_{\mathrm{out}}$ odd).
- If $q \ge 2k$, then $r \ge 2k$ and every $x \in A$ has $c'_x := |N_S(x)| \le k + \Delta = k + r - q \le r - k$, so $\Sigma_S = \sum_{x \in A} c'_x(r - c'_x) \ge (kr + q)(r - k) \ge k(r + 2)(r - k) > k\binom{r}{2}$, contradicting the clique double-star bound $\Sigma_S \le k\binom{r}{2}$.
- If $q = 2k - 1$, then $r \ge 2k - 1$ and $c'_x \le r - k + 1$ (achieved by at most one $x_0 \in A$, costing at most $r - 2k + 1$ below $k(r - k)$), giving $\Sigma_S \ge (kr + 2k - 1)(r - k) - (r - 2k + 1)$. Subtracting $k\binom{r}{2}$ yields a quadratic in $r$ whose value at $r = 2k - 1$ is $(2k - 1)(k - 1) > 0$ and whose derivative for $r \ge 2k - 1$ is $\ge k^2 + \frac{3}{2}k - 2 > 0$ for all $k \ge 2$, contradiction. $\square$

### 2e. Two-Star Anti-Separation Lemma & Win Spanning-Tree Corollary (All $k \ge 1$)

**Proposition 2e (Two-Star Anti-Separation).** Let $G$ be a connected graph with $\mathrm{tree}(G) \le k + 2$, and let $S_1 = \{u_1\} \cup A_1$ and $S_2 = \{u_2\} \cup A_2$ be two vertex-disjoint induced stars with no edges between $S_1$ and $S_2$ and $\mathrm{dist}_G(S_1, S_2) = d \ge 2$. Let $Q = x_1 - z_1 - w_1 - \dots - w_s - z_2 - x_2$ be a shortest path between $S_1$ and $S_2$ ($z_1 = z_2$ if $d = 2$). Then:
$$|A_1| + |A_2| + \mathbf{1}_{z_1 \not\sim u_1} + \mathbf{1}_{z_2 \not\sim u_2} \le 2k + 4 - 2d \le 2k.$$
*(Proof: Add the two complementary induced trees $T^* = Q_{\mathrm{int}} \cup N_{A_1}(z_1) \cup N_{A_2}(z_2)$ and $T = Q_{\mathrm{int}} \cup P_1 \cup P_2 \cup (A_1 \setminus N(z_1)) \cup (A_2 \setminus N(z_2))$ on $Q_{\mathrm{int}} := Q \setminus \{x_1, x_2\}$, cancelling $|N_{A_1}(z_1)| + |N_{A_2}(z_2)|$.)*

**Corollary 2f (Spanning Tree with $\Delta(T) \le 3$, All $k \ge 1$).** Every $k$-connected graph $G$ with $\mathrm{tree}(G) \le k + 2$ has a spanning tree $T$ of maximum degree $\Delta(T) \le 3$. *(Immediate from Theorem 2c, $c(G - S) \le |S| + 1 \le |S| + 2$, via Win's Theorem (1989).)*

**Proposition 2g (General-$k$ Star Radius Bound, All $k \ge 1$).** Let $G$ be a connected graph with $\mathrm{tree}(G) \le k + 2$ and let $T = \{u\} \cup A$ be any induced star $K_{1, s}$ ($1 \le s \le k + 1$). Every vertex $x \in V(G)$ lies at distance $D$ from $T$ satisfying
$$2D + \mathbf{1}_{v \not\sim u} \le 2k + 3 - s,$$
where $v \in N(T)$ is the entry vertex of a shortest path from $x$ to $T$. In particular, every saturated star ($s = k + 1$) has radius $D \le \lfloor (k + 2)/2 \rfloor$ (tight for all $k \ge 1$, recovering Theorem K3-C at $k = 3$). *(Proof: Add the two complementary induced trees $T'' = \{x_D, \dots, x_1\} \cup N_A(v)$ and $T' = \{x_D, \dots, x_1\} \cup P_u \cup (A \setminus N_A(v))$ on the shortest path $x_D - \dots - x_1(=v)$.)*

---

## 3. All Claw-Free Graphs & All Cographs (All $k \ge 1$)

**Theorem 3a (All Claw-Free Graphs).** WOWII #199 holds for **every** finite simple connected claw-free ($K_{1,3}$-free) graph $G$ (in particular, for the line graph $L(H)$ of every multigraph $H$).

**Proof.** In a claw-free graph, every induced tree is an induced path, so $\mathrm{tree}(G) \le k + 2$ is equivalent to $G$ being $(K_{1,3}, P_{k+3})$-free. Let $k := \kappa(G) \ge 1$:
- **$k = 1$:** Connected $(K_{1,3}, P_4)$-free $\implies$ traceable by Theorem 1.
- **$k = 2$:** $2$-connected $(K_{1,3}, P_5)$-free $\implies$ Hamiltonian (hence traceable) by Broersma–Veldman (1990) (every $2$-connected $(K_{1,3}, P_6)$-free graph is Hamiltonian).
- **$3 \le k \le 6$:** Since $k + 3 \le 9 \le 11$, $G$ is $3$-connected and $(K_{1,3}, P_{11})$-free, hence Hamiltonian (and traceable) by Łuczak–Pfender (2004).
- **$k \ge 7$:** Every $7$-connected claw-free graph is Hamiltonian (hence traceable) by Kaiser–Vrána (2012). $\square$

**Theorem 3b (All Cographs / $P_4$-Free Graphs).** WOWII #199 holds for **every** finite simple connected $P_4$-free graph (cograph) $G$ for all $k \ge 1$.

**Proof.** By standard induction on $|V(G)|$, the path-cover number $\pi(G)$ of any cograph $G$ equals $\max\big(1, \max_{S \subseteq V(G)} (c(G - S) - |S|)\big)$:
- If $G = G_1 \sqcup G_2$, taking $S = S_1 \cup S_2$ gives $c(G - S) - |S| = \pi(G_1) + \pi(G_2) = \pi(G)$.
- If $G = G_1 \vee G_2$ ($n_i := |V(G_i)|$), whenever $\pi(G_1) \le n_2 + 1$ and $\pi(G_2) \le n_1 + 1$, splitting paths into vertices as needed lets us interleave $G_1$ and $G_2$ into a single Hamiltonian path ($\pi(G) = 1$); otherwise WLOG $\pi(G_1) > n_2 + 1$, so interleaving $V(G_2)$ gives $\pi(G) \le \pi(G_1) - n_2$, while $S = S_1 \cup V(G_2)$ achieves $c(G - S) - |S| = \pi(G_1) - n_2$.

By Theorem 2c, every connected graph with $\mathrm{tree}(G) \le \kappa(G) + 2$ satisfies $c(G - S) - |S| \le 1$ for all $S$, hence $\pi(G) = 1$, i.e. $G$ has a Hamiltonian path. $\square$

**Theorem 3c (All $\{K_2 + P_3,\, K_2 + K_3\}$-Free Graphs — Including All $2K_2$-Free, Split, Pseudo-Split, and Co-Chordal Graphs, All $k \ge 1$).** Let $G$ be a finite simple connected graph with $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$. Suppose $G$ is **$\{K_2 + P_3,\, K_2 + K_3\}$-free** (equivalently, no edge $ab$ is anticomplete to a 3-vertex path $c - d - e$ in $G$). Then $G$ has a Hamiltonian path.

*Attribution:* This theorem builds directly on (i) David Torcivia's `G + z` 2-factor / spanning path-and-cycles cover theorem ([`davidtorcivia/conjecture-199`](https://github.com/davidtorcivia/conjecture-199), Zenodo `10.5281/zenodo.24703991`), and (ii) `jakobschw17`'s uniform all-$k$ Pósa-rotation gap-counting theorem for split graphs ([`jakobschw17/wowii-199-split`](https://github.com/jakobschw17/wowii-199-split)), extending the latter uniformly from split graphs ($\{2K_2, C_4, C_5\}$-free) to all $2K_2$-free graphs and all $\{K_2 + P_3,\, K_2 + K_3\}$-free graphs.

**Proof.** Let $k := \kappa(G) \ge 1$. If $k \le 2$, $G$ is traceable by Theorems 1 and 4 (and for $k = 3$, also by Torcivia's $\kappa = 3$ theorem). Assume $k \ge 3$ and suppose for contradiction that $G$ is not traceable.

1. **Minimal path-and-cycles cover:** By Torcivia's 2-factor theorem for $G + z$ ($k \ge 3$), $G + z$ has a 2-factor; choose one with the minimum number of cycles and delete $z$ from its cycle to obtain a spanning path $P$ ($|V(P)| \ge 2$) and residual cycles $C_1, \dots, C_r$ ($r \ge 1$). Let $X \subseteq V(P)$ be the set of all endpoints reachable from $P$ by reversals and Pósa rotations. By minimality of $r$, $|V(P)| \ge 3$, no reordering of $P$ has adjacent endpoints, and **$X$ is anticomplete to $V(C_1) \cup \dots \cup V(C_r)$**.
2. **Extracting $H_3 \subseteq C_1$:** Since $C_1$ is a cycle of length $\ge 3$, take three consecutive vertices $w_1 - w_2 - w_3$ along $C_1$. Then $H_3 := \{w_1, w_2, w_3\}$ induces either $P_3$ or $K_3$, and $X$ is anticomplete to $H_3$.
3. **$X$ is independent:** If $x_1 x_2 \in E(G)$ for some $x_1, x_2 \in X$, then $\{x_1, x_2\}$ is an edge anticomplete to $H_3$, inducing $K_2 + P_3$ or $K_2 + K_3$, contradiction.
4. **Every singleton gap hits $H_3$:** Since $X$ is independent and contains both endpoints of $P$, $P - X$ decomposes into exactly $|X| - 1$ maximal contiguous subpaths (gaps) $B$. By `jakobschw17`'s gap-counting lemma (`ROTATIONS.md` §3):
   - Every non-singleton gap $B$ ($|B| \ge 2$) has no interior vertex adjacent to $X$ and disjoint $X$-neighborhoods at its two ends $u, v$, so a shortest $u,v$-path in $G[B]$ plus those $X$-leaves induces a tree of order $\ge 2 + e(X, B) \le k + 2$, giving $e(X, B) \le k$.
   - For every singleton gap $B = \{u\}$, $u$ is adjacent on $P$ to a vertex $x \in X$. If $u$ had no neighbor in $H_3$, then the edge $ux$ would be anticomplete to $H_3$, inducing $K_2 + P_3$ or $K_2 + K_3$, contradiction. Hence $u$ has a neighbor $w \in H_3 \subseteq V(C_1)$. Since $w \not\sim X$, $\{u\} \cup (N(u) \cap X) \cup \{w\}$ is an induced star $K_{1, e(X, \{u\}) + 1}$, giving $e(X, \{u\}) + 2 \le k + 2 \implies e(X, \{u\}) \le k$.
5. **Contradiction:** Since $X$ is independent and all neighbors of $X$ lie on $P$,
   $$k|X| \le \sum_{x \in X} d_G(x) = \sum_{B} e(X, B) \le k(|X| - 1),$$
   impossible. Hence $G$ has a Hamiltonian path (and `jakobschw17`'s polynomial-time Pósa-rotation merging routine constructs it without needing any structural decomposition). $\square$

**Corollary 3d (All $2K_2$-Free, Pseudo-Split, and Co-Chordal Graphs, All $k \ge 1$).** Every connected $2K_2$-free graph (in particular, every split, pseudo-split, or co-chordal graph) with $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path. *(Immediate from Theorem 3c, since both $K_2 + P_3$ and $K_2 + K_3$ contain $2K_2$.)* $\square$

**Lemma 3e-0 (Zero Common Type-2 Portal Occurrences in All Chordal Graphs, All $k \ge 3$).** Let $G$ be **any** non-traceable **chordal** graph (no induced cycle $C_{\ge 4}$) with $\kappa(G) \ge 3$ and $\mathrm{tree}(G) \le \kappa(G) + 2$, let $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$) be a minimum-cycle spanning cover from $G + z$, and let $H_1, \dots, H_q$ be the connected components of $G[X]$. Then **no component $H_j$ meets both distinct portals of any non-singleton interval $B$** ($r_j = 0$ for all $j$, killing the entire $N^+$ error term in Torcivia's incidence identity).

**Proof.** Suppose $H_j$ meets both distinct portals $u, v$ of a non-singleton interval $B$ ($|B| \ge 2$). By portal disjointness, $N(u) \cap N(v) \cap H_j = \emptyset$. Take a shortest path $R$ in $H_j$ between $N(u) \cap H_j$ and $N(v) \cap H_j$ (so $|V(R)| \ge 2$, $R$ is chordless, and no interior vertex of $R$ sees $u$ or $v$), and a shortest $u,v$-path $Q$ in $G[B]$ (so $|V(Q)| \ge 2$, $Q$ is chordless, and no interior vertex of $Q$ sees $X \supseteq V(R)$). Then $V(Q) \cup V(R)$ induces a cycle of length $|V(Q)| + |V(R)| \ge 4$, contradicting chordality. $\square$

**Theorem 3e (All Chordal $(P_3 + K_3)$-Free Graphs, All $k \ge 1$).** Let $G$ be a finite simple connected **chordal** graph containing no induced $P_3$ anticomplete to a triangle $K_3$ (allowing arbitrarily large disjoint cliques $K_a + K_b$). If $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

*Attribution:* Combines David Torcivia's `G + z` 2-factor theorem and **Block Invariance Lemma** (`lem:f-inv` in [`davidtorcivia/conjecture-199`](https://github.com/davidtorcivia/conjecture-199)), `@jakobschw17`'s Pósa-rotation gap-counting framework ([`jakobschw17/wowii-199-split`](https://github.com/jakobschw17/wowii-199-split)), and Lemma 3e-0 above.

**Proof.** For $k \le 2$, apply Theorems 1 and 4. Assume $k := \kappa(G) \ge 3$ and suppose for contradiction $G$ is not traceable. Take Torcivia's minimum-cycle spanning cover $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$) from $G + z$, let $X$ be the Pósa-reachable endpoint set of $P$, and let $H_1, \dots, H_q$ be the connected components of $G[X]$.

1. **Extracting a triangle $T_3 \subseteq V(C_1)$:** Since $G$ is chordal and $C_1$ is a cycle of length $\ell \ge 3$, induction on $\ell$ (splitting along a chord when $\ell \ge 4$) shows $G[V(C_1)]$ contains a triangle $T_3 \cong K_3$, completely anticomplete to $X$.
2. **Every component $H_j$ of $G[X]$ is a clique:** A connected graph is a clique iff it is $P_3$-free. If any $H_j$ were not a clique, it would contain an induced $P_3$ anticomplete to $T_3$, giving an induced $P_3 + K_3$, contradiction.
3. **One block per component ($b_j = 1$, hence $m = q - 1$ intervals):** For any $H_j$, take a rotated path $P'$ ending at $v \in H_j$. By Torcivia's Block Invariance Lemma (`lem:f-inv`), $v$ is nonadjacent to the right endpoint of every nonsuffix $H_j$-block. Since $H_j$ is a clique, $v$ is adjacent to every other vertex of $H_j$, so no nonsuffix block exists. Thus $b_j = 1$ for all $j$, and $P - X$ has exactly $m = \sum_{j=1}^q b_j - 1 = q - 1$ intervals.
4. **Gap count contradiction:** Let $\mathcal{H}(B)$ be the set of components $H_j$ with a neighbor in $B$:
   - If $|B| \ge 2$ (portals $u \ne v$): by Lemma 3e-0 ($r_j = 0$), $\mathcal{H}(u)$ and $\mathcal{H}(v)$ are disjoint. Picking one neighbor in $H_j$ per $j \in \mathcal{H}(u) \cup \mathcal{H}(v)$ gives an independent set attached to the ends of a shortest $u,v$-path $Q$ in $G[B]$, forming an induced tree of order $\ge 2 + |\mathcal{H}(B)| \le k + 2$, so $|\mathcal{H}(B)| \le k$.
   - If $B = \{u\}$ (singleton): $u$ lies between two distinct components of $G[X]$ on $P$, giving neighbors $x, y \in X$ with $x \not\sim y$ (so $\{x, u, y\}$ is an induced $P_3$). Since $G$ is $(P_3 + K_3)$-free, $u$ has a neighbor $w \in T_3 \subseteq V(C_1)$. Picking one neighbor in $H_j$ per $j \in \mathcal{H}(u)$ plus $w$ yields an induced star $K_{1, |\mathcal{H}(u)| + 1}$, so $|\mathcal{H}(u)| \le k$.
   By $k$-connectivity and Lemma 3e-0 ($r_j = 0$), every $H_j$ hits $d_{\mathrm{int}}(H_j) = n_j \ge k$ distinct intervals, giving $kq \le \sum_{j=1}^q n_j = \sum_B |\mathcal{H}(B)| \le km = k(q - 1)$, contradiction. $\square$

**Theorem 3f (All Cocomparability Graphs — Including All Interval, Permutation, Trapezoid, and Co-Bipartite Graphs, All $k \ge 1$).** Every finite simple connected cocomparability graph $G$ with $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path.

**Proof.** Form $G^+ := G + z$ by adding a new universal vertex $z$ adjacent to every vertex of $G$. Since $\overline{G^+} = \overline{G} \sqcup \{z\}$ is obtained from the comparability graph $\overline{G}$ by adding an isolated vertex, $\overline{G^+}$ remains transitively orientable, so $G^+$ is a cocomparability graph on $|V(G)| + 1 \ge 3$ vertices. Every vertex cut $S'$ of $G^+$ must contain $z$ (since $z$ is universal), so writing $S' = S \cup \{z\}$ with $S \subseteq V(G)$, Theorem 2c (`scattering_bound`) yields
$$c(G^+ - S') = c(G - S) \le |S| + 1 = |S'|.$$
Hence $G^+$ is $1$-tough. By Deogun–Kratsch–Steiner (*Discrete Mathematics* 170, 1997, "1-Tough cocomparability graphs are Hamiltonian"), $G^+$ has a Hamiltonian cycle; deleting $z$ yields a Hamiltonian path of $G$. *(This also confirms Remark `lem:cl-cocomp` of Torcivia's paper.)* $\square$

**Theorem 3g (All Planar and Projective-Planar Graphs, All $k \ge 1$).** Every finite simple connected planar or projective-planar graph $G$ with $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path.

**Proof.** For $\kappa(G) \le 3$, apply Theorems 1 and 4 (for $\kappa \le 2$) and David Torcivia's $\kappa = 3$ theorem ([`davidtorcivia/conjecture-199`](https://github.com/davidtorcivia/conjecture-199)). For $\kappa(G) \ge 4$, every $4$-connected planar graph is Hamiltonian by Tutte (1956), and every $4$-connected projective-planar graph is Hamiltonian by Thomas–Yu (1994). $\square$

---

## 4. The $\kappa(G) = 2$ Case

**Theorem 4.** Every $2$-connected $(P_5, K_{1,4}, \text{fork})$-free graph $G$ has a Hamiltonian path.

**Proof Outline (Lemmas 1–3 human-proved; Lemmas 4–5 closed via Pósa rotation + SAT-verified finite cores):**

Suppose $G$ has no Hamiltonian path. Let $P = v_1 - v_2 - \dots - v_\ell$ be a longest path and $C$ a component of $G - V(P)$. Let $N_P(C) = \{u_1 < \dots < u_t\}$ ($t \ge 2$). Standard longest-path properties give:
- **Chvátal–Erdős:** $I^+ = \{v_1, u_1^+, \dots, u_t^+, w\}$ and $I^- = \{v_\ell, u_1^-, \dots, u_t^-, w\}$ are independent sets for any $w \in C$; also $v_1 v_\ell \notin E$.
- **Skip-and-Splice (Lemma A):** If $u_i^- u_i^+ \in E$, then $u_i$ is non-adjacent to $v_1, v_\ell$, and $u_j^\pm$ ($j \ne i$).
- **Skippable-Bridge (Lemma B):** If $x \in V(P) \setminus \{v_1, v_\ell\}$ satisfies $x^- x^+ \in E$, then $x$ has at most one neighbor in $I^+$ (and at most one in $I^-$).
- **Crossover (Lemma C):** For any path edge $x - x^+$ on $P$, no pair in $I^+$ (or $I^-$) can attach to $(x, x^+)$ in the lengthening orientation.

1. **Lemma 1 (Common Neighbor):** Any two $u_1, u_2 \in N_P(C)$ share a common neighbor $w \in C$.
   *Proof:* Let $Q = u_1 - w_1 - \dots - w_q - u_2$ be a shortest path through $C$. Then $w_1 - \dots - w_q - u_2 - u_2^+$ is an induced path of $q + 2$ vertices, so $q \le 2$. If $q = 2$, fork-freeness on $\{u_1^-, u_1^+, u_1, w_1, w_2\}$ and $\{u_2^-, u_2^+, u_2, w_2, w_1\}$ forces $u_1^- u_1^+, u_2^- u_2^+ \in E$; Lemma A then gives $u_1 u_2^+, u_2 u_1^+ \notin E$; $P_5$-freeness on $\{u_1^+, u_1, w_1, w_2, u_2\}$ forces $u_1 u_2 \in E$; then $\{u_1^+, u_1, u_2, w_2, u_2^+\}$ is an induced fork, contradiction. Thus $q = 1$.

2. **Lemma 2 (No Distant Attachment Edge):** $v_1 \not\sim u_j, u_j^-, u_j^+$ for all $j \ge 2$, and symmetrically $v_\ell \not\sim u_i, u_i^-, u_i^+$ for all $i \le t - 1$.
   *Proof:* $v_1 \not\sim u_j^-$ because $v_\ell - \dots - u_j - w - u_1 - \dots - v_1 - u_j^- - \dots - u_1^+$ has length $\ell + 1$. If $v_1 \sim u_j$, Lemma A gives $u_j^- u_j^+ \notin E$, so $\{u_j, u_j^-, u_j^+, v_1, w\}$ is an induced $K_{1,4}$, contradiction.

3. **Lemma 3 (Two-Sided Length-3 Shortest Paths):** Since $G - u_1$ and $G - u_t$ are connected, $P_5$-freeness + Lemma 2 yield shortest paths $R_1 = v_1 - r_1 - u_j - w$ ($j \ge 2$) and $R_2 = v_\ell - r_2 - u_i - w$ ($i \le t - 1$). Fork-freeness on $\{v_1, r_1, u_j, w, u_j^\pm\}$ forces $r_1 \sim u_j^-, u_j^+$, so $r_1 \in V(P) \setminus \{v_1, v_\ell\}$ (else splice $r_1$ between $u_j$ and $u_j^+$). Lemma B forces $r_1^- r_1^+ \notin E$; fork-freeness on $\{r_1^-, r_1^+, r_1, u_j, w\}$ forces $u_j \sim r_1^-$ or $r_1^+$ (since $w \sim r_1^\pm$ violates Chvátal–Erdős / Lemma 2). Symmetrically for $r_2$.

4. **Lemma 4 (Case A: $r_1 = r_2 = r$):**
   - If $i < j$ with $j < t$ or $i > 1$: $\{r, v_1, v_\ell, u_i^+, u_j^+\}$ (or $I^-$) is an induced $K_{1,4}$.
   - If $i = 1, j = t$: 1-line Hamiltonian-cycle-of-$P$ non-edges ($r^- \not\sim v_\ell$, $r^+ \not\sim v_1$) + `C_cross` render the 12-vertex core UNSAT across all positions of $r$ (`left`, `mid`, `right`).
   - If $i = j$ ($1 < m < t$): the 11-vertex core (including $u_1, u_1^+$) is UNSAT across all positions (`L`, `R`).

5. **Lemma 5 (Case B: $r_1 \ne r_2$, $v_1 \not\sim r_2$, $v_\ell \not\sim r_1$):**
   - $r_1 \sim r_2$ is forced (1-line $P_5$ if $i = j$; UNSAT in 22 tree clauses on the 11-vertex core if $i < j$).
   - **Subcase B1 ($v_1 \sim u_1$ or $v_\ell \sim u_t$):** Verified UNSAT across all 12 orderings of $(r_1, r_2)$ without Pósa rotation.
   - **Non-circular Corollary:** For *every* longest path $P'$ with $w \notin V(P')$, neither endpoint of $P'$ is adjacent to *any* vertex of $N_P(w)$.
   - **Subcase B2 ($v_1 \not\sim u_1$ and $v_\ell \not\sim u_t$):** Pósa rotation on $v_1 \sim r_1$ (new endpoint $r_1^-$) and $v_\ell \sim r_2$ (new endpoint $r_2^+$) forces $r_1^-, r_2^+ \not\sim N_P(w)$ by the Corollary. For $i = j = m$ ($1 < m < t$), $2$-connectivity of $G - u_m$ yields a shortest $v_1$–$w$ path hitting some $u_k \ne u_m$ (reducing to Case A or $i \ne j$ when $v_1 \not\sim u_1$, while $v_1 \sim u_1$ is UNSAT). All $4{,}104$ orderings and vertex coincidences of Case A and Case B are verified 100% UNSAT in pure Python by [`verify_k2_degeneracies.py`](verify_k2_degeneracies.py) (and [`verify_k2_complete.py`](verify_k2_complete.py)). $\square$

---

## 5. General-$k$ Longest-Path Invariant & Obstruction Family

### 5a. General-$k$ Longest-Path Invariants (All $k \ge 1$)

**Proposition 5a (Path-Edge Common-Neighbor Cap — Full $I^+$, All $k \ge 1$).** Let $G$ be a $k$-connected non-traceable graph with $\mathrm{tree}(G) \le k + 2$, let $P = v_1 - \dots - v_\ell$ be a longest path, $C$ a component of $G - V(P)$, $N_P(C) = \{u_1 < \dots < u_t\}$ ($t \ge k$), $w \in C$, and $I^+ := \{v_1, u_1^+, \dots, u_t^+, w\}$ ($|I^+| = t + 2 \ge k + 2$). Then for **every** path edge $x - x^+$ on $P$ with $x, x^+ \notin I^+$:
$$\big|N(x) \cap N(x^+) \cap I^+\big| \le 1, \qquad \text{and hence} \qquad \big|N(x) \cap I^+\big| + \big|N(x^+) \cap I^+\big| \le k + 2.$$

**Proof.** $w$ cannot be adjacent to both $x$ and $x^+$. No two distinct $u_i^+, u_j^+$ can both be adjacent to both $x$ and $x^+$ (Crossover Lemma C). Nor can $v_1$ and $u_i^+$ both be adjacent to both $x$ and $x^+$: if $x < x^+ < u_i^+$, then $v_\ell - \dots - u_i^+ - x - x^- - \dots - v_1 - x^+ - \dots - u_i - w$ has length $\ell + 1$; if $u_i^+ < x < x^+$, then $w - u_i - u_i^- - \dots - v_1 - x - x^- - \dots - u_i^+ - x^+ - \dots - v_\ell$ has length $\ell + 1$. Thus $|N(x) \cap N(x^+) \cap I^+| \le 1$. Applying the induced double-star bound to $\{x, x^+\} \cup ((N(x) \triangle N(x^+)) \cap I^+)$ gives $|N(x) \cap I^+| + |N(x^+) \cap I^+| \le k + 2$. $\square$

**Proposition 5b (Shortest Bridge Through $C$, All $k \ge 2$).** Under the same hypotheses (note $k = 1$ is vacuous by Theorem 1), for any two attachments $u_1 < u_2$ in $N_P(C)$, a shortest path $Q = u_1 - w_1 - \dots - w_q - u_2$ through $C$ satisfies **$q \le k - 1$** (in particular, $q = 1$ for $k = 2$, recovering Lemma 1).

**Proof.** If $q \ge k + 1$, then $w_1 - \dots - w_q - u_2 - u_2^+$ is an induced path of order $q + 2 \ge k + 3$, contradiction; hence $q \le k$. Suppose $q = k$ (so $Q = u_1 - w_1 - \dots - w_k - u_2$). Note $u_1 > v_1$ (else $w_1 - v_1 - \dots - v_\ell$ lengthens $P$) and $u_2 < v_\ell$ (similarly), so $u_1^-, u_1^+, u_2^-, u_2^+$ all exist. Adding $u_2^-$ to the induced $(k + 2)$-path $w_1 - \dots - w_k - u_2 - u_2^+$ forces $u_2^- u_2^+ \in E$ (since $u_2^- \not\sim w_1, \dots, w_k$). By Chvátal–Erdős, $u_1^+ u_2^+ \notin E$, so $u_1^+ \ne u_2^-$; Skip-and-Splice (Lemma A) then gives $u_2 \not\sim u_1^+$. Symmetrically, adding $u_1^-$ to $u_1^+ - u_1 - w_1 - \dots - w_k$ forces $u_1^- u_1^+ \in E$, and Lemma A gives $u_1 \not\sim u_2^+$. Now $\{u_1^+, u_1, w_1, \dots, w_k, u_2\}$ has order $k + 3$, and since $Q$ is shortest and $u_2 \not\sim u_1^+$, its only possible chord is $u_1 u_2$, forcing $u_1 \sim u_2$. Then $\{u_1^+, u_1, u_2, u_2^+, w_2, \dots, w_k\}$ induces a tree of order $4 + (k - 1) = k + 3$ (edges $u_1^+ - u_1 - u_2 - u_2^+$ and $u_2 - w_k - \dots - w_2$; no chords since $u_1^+ \not\sim u_2, u_2^+$, $u_1 \not\sim u_2^+$, $u_1^+, u_2^+ \notin N_P(C)$, and $Q$ is shortest so $u_1 \not\sim w_2, \dots, w_k$ and $u_2 \not\sim w_2, \dots, w_{k-1}$), contradiction. Thus $q \le k - 1$. $\square$

**Proposition 5c (Adjacent-Skip Swap Lemma, All $k \ge 1$).** If $x, x^+$ are consecutive internal vertices on $P$ that are both skippable ($x^- x^+ \in E$ and $x x^{++} \in E$), then $|N(\{x, x^+\}) \cap I^+_0| \le 1$.

**Proof.** By Lemma B, each of $x, x^+$ has at most one neighbor in $I^+_0$. Suppose $a \in N(x) \cap I^+_0$ and $b \in N(x^+) \cap I^+_0$ with $a \ne b$. If $a, b \in \{u_1^+, \dots, u_t^+\}$, one orientation is a lengthening crossover on $P$, and the reverse orientation becomes a lengthening crossover after swapping $x$ and $x^+$ along $x^- - x^+ - x - x^{++}$. If $a = w$ ($x = u_i$), then $x^+ = u_i^+ \in I^+_0$ cannot be adjacent to $b \in I^+_0$. If $b = w$ ($x^+ = u_i$, $x = u_i^-$) and $a = u_j^+$ ($j \ne i$), then $x^- - u_i$ gives a path of length $\ell + 1$ via $u_i - w - u_j$ and $u_j^+ - u_i^- - u_i^+$. $\square$

### 5b. Obstruction to Chvátal–Erdős Reduction ($G(m, k)$, All $k \ge 2$)

For every $k \ge 2$ and $m \ge 2$, define $G(m, k)$ on $(k + 1)m + k$ vertices:
- $m$ independent $k$-sets $P_1, \dots, P_m$ forming the complete $m$-partite graph $K_{k,\dots,k}$,
- $m$ private vertices $c_1, \dots, c_m$ with $N(c_i) = P_i$,
- $k$ vertices $z_1, \dots, z_k$ with $N(z_j) = P_1 \cup \dots \cup P_m$.

Then $\kappa(G(m, k)) = k$, $\mathrm{tree}(G(m, k)) = k + 2$, and $\alpha(G(m, k)) = m + k \to \infty$ (all traceable). Thus no bound of the form $\alpha(G) \le f(\mathrm{tree}(G))$ can prove WOWII #199 for any $k \ge 2$. Proposition 5a shows why $G(m, k)$-style universal vertices cannot appear along a longest path of a non-traceable graph (in $G(m, k)$, every edge in $G - I$ shares $k$ neighbors in $I$, giving degree sum $2k + 2$ rather than $\le k + 2$).

### 5c. General-$k$ Saturated-Gap Overlap & Portal-Locking Lemma (All $k \ge 3$)

Combining Torcivia's spanning cover theorem ($k \ge 3$), `jakobschw17`'s gap-counting lemma, and Propositions 2e–2g yields the following general-$k$ structural constraint for **arbitrary** (not necessarily restricted-class) non-traceable graphs whenever the Pósa-reachable endpoint set $X$ is independent:

**Proposition 5d (Saturated-Gap Overlap & Portal-Locking, All $k \ge 3$).** Let $G$ be a non-traceable graph with $\kappa(G) = k \ge 3$ and $\mathrm{tree}(G) \le k + 2$, let $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$) be a minimum-cycle spanning cover from $G + z$, and let $X$ be the Pósa-reachable endpoint set of $P$. If $X$ is independent, then:
1. *(jakobschw17)* There exist at least $h \ge k$ singleton gaps $U = \{u_1, \dots, u_h\} \subseteq V(P) \setminus X$ such that $|N(u_i) \cap X| = k + 1$ and $N(u_i) \cap V(C_1) = \emptyset$ for all $i$.
2. *(Pairwise Overlap)* For every distinct $u_i, u_j \in U$,
   $$|N(u_i) \cap N(u_j) \cap X| \ge \begin{cases} \lceil (k + 2)/2 \rceil & \text{if } u_i \sim u_j, \\ \lceil (k + 3)/2 \rceil & \text{if } u_i \not\sim u_j. \end{cases}$$
3. *(Portal-Locking Against $C_1$)* Every vertex $p \notin X$ adjacent to both some $u_i \in U$ and some $w \in V(C_1)$ must be a portal with $|N(p) \cap N(u_i) \cap X| \ge 2$.

**Proof.** (1) Follows from $k|X| \le \sum_B e(X, B) \le k(|X| - 1) + h$. (2) If $u_i \sim u_j$, the double star on $u_i u_j$ with independent leaves $(N(u_i) \cap X) \triangle (N(u_j) \cap X)$ has order $2 + 2(k + 1 - c) \le k + 2$, giving $c \ge \lceil (k + 2)/2 \rceil$. If $u_i \not\sim u_j$, then $N(u_i) \cap N(u_j) \cap X \ne \emptyset$ (else the disjoint stars $\{u_i\} \cup (N(u_i) \cap X)$ and $\{u_j\} \cup (N(u_j) \cap X)$ at distance $d \ge 2$ violate Proposition 2e: $2k + 2 \le 2k$); picking $x \in N(u_i) \cap N(u_j) \cap X$, the induced tree on $\{u_i, x, u_j\} \cup ((N(u_i) \cap X) \triangle (N(u_j) \cap X))$ has order $3 + 2(k + 1 - c) \le k + 2$, giving $c \ge \lceil (k + 3)/2 \rceil$. (3) Since $w \not\sim u_i$ and $w \not\sim X$, $\{w, p, u_i\} \cup ((N(u_i) \cap X) \setminus N(p))$ is an induced tree of order $3 + (k + 1) - |N(p) \cap N(u_i) \cap X| \le k + 2$, giving $|N(p) \cap N(u_i) \cap X| \ge 2$. $\square$

**Proposition 5e (Universal Row Bound, Singleton-Contact Cost, and Saturated-Gap Cap, All $k \ge 3$).** Under the hypotheses of Proposition 5d (arbitrary non-traceable graph with $\kappa(G) = k \ge 3$, $\mathrm{tree}(G) \le k + 2$, and independent $X$), let $A := U$ ($a := |A|$) be the saturated singleton gaps, $B$ the remaining gaps, and $e_s := k - e(X, s) \ge 0$ ($s \in B$). Then for every $u \in A$ (writing $A_u := N(u) \cap X$):
1. **(General-$k$ Row Inequality & Even-$k$ Non-Edge Sharpening):**
   $$(a - 1)\lceil k / 2 \rceil + \mathbf{1}_{k\text{ even}}\,\bar{d}_A(u) + \sum_{s \in B} \big(e(A_u, s) + e_s\big) \le k^2 - k,$$
   where $\bar{d}_A(u) := |\{v \in A \setminus \{u\} : u \not\sim v\}|$. In particular, $k \le a \le 2k - 1$ for even $k \ge 4$, $a \le 2k - 3$ for odd $k \ge 5$, and $a \le 4$ for $k = 3$.
2. **(Universal Singleton-Contact Cost $\ge 2$):** Every singleton gap $s \in B$ that has a neighbor $w \in V(C_1)$ satisfies
   $$e(A_u, s) + e_s \ge 2.$$
3. **(Mandatory Non-Singleton $C_1$-Contact for $k \in \{3, 4, 5\}$):** For $k \in \{3, 4, 5\}$, $N(C_1)$ cannot consist solely of singleton gaps (since $(k - 1)\lceil k/2 \rceil + 2k > k^2 - k$: $10 > 6$, $14 > 12$, $22 > 20$ respectively).

**Proof.** (1) Double counting edges incident to $X$ gives $k + \sum_{x \in X} \sigma_x + \sum_{s \in B} e_s = a$, where $\sigma_x := d_G(x) - k \ge 0$. Counting edges from $A_u$ ($|A_u| = k + 1$) to all other gaps gives
$$\sum_{v \in A \setminus \{u\}} |A_u \cap A_v| + \sum_{s \in B} e(A_u, s) = (k - 1)(k + 1) + \sum_{x \in A_u} \sigma_x \le k^2 - 1 + a - k - \sum_{s \in B} e_s.$$
By Proposition 5d(2), $|A_u \cap A_v| \ge \lceil (k + 2)/2 \rceil = \lceil k/2 \rceil + 1$ for every $v \in A \setminus \{u\}$, and when $k$ is even and $u \not\sim v$ this sharpens by $+1$ to $|A_u \cap A_v| \ge \lceil (k + 3)/2 \rceil = k/2 + 2$. Substituting into the sum over $v \in A \setminus \{u\}$ and moving $a$ and $\sum e_s$ to the left yields $(a - 1)\lceil k/2 \rceil + \mathbf{1}_{k\text{ even}}\,\bar{d}_A(u) + \sum_{s \in B} (e(A_u, s) + e_s) \le k^2 - k$, from which the upper bounds on $a$ follow immediately.
(2) Let $s \in B$ be a singleton gap with $s \sim w \in V(C_1)$, and let $m_s := e(A_u, s) = |N(s) \cap A_u|$:
- If $m_s = 0$: Proposition 5d(3) gives $s \not\sim u$, so the two stars $\{u\} \cup A_u$ ($k + 1$ leaves) and $\{s\} \cup (N(s) \cap X) \cup \{w\}$ ($k - e_s + 1$ leaves) are vertex-disjoint and anticomplete; Proposition 2e forces $(k + 1) + (k - e_s + 1) \le 2k \implies e_s \ge 2$.
- If $m_s \ge 1$ and $s \sim u$: Proposition 5d(3) gives $m_s \ge 2$.
- If $m_s \ge 1$ and $s \not\sim u$: picking $x \in N(s) \cap A_u$, the induced tree $\{w, s, x, u\} \cup (A_u \setminus N(s))$ has order $4 + (k + 1 - m_s) \le k + 2 \implies m_s \ge 3$.
In all three cases $e(A_u, s) + e_s \ge 2$. (3) Follows from (1), (2), $a \ge k$, and $|N(C_1)| \ge k$ by $k$-connectivity. $\square$

**Proposition 5f (Universal Non-Singleton Gap Cost & Anti-Separation Bound, All $k \ge 3$).** Under the hypotheses of Proposition 5e, let $B_s \in B$ be **any** non-singleton gap ($|B_s| \ge 2$, distinct portals $p_1 \ne p_2$, shortest $p_1, p_2$-path $Q$ in $G[B_s]$, $L_i := N(p_i) \cap X$, $|L_1| + |L_2| = k - e_s$), and fix any $u \in A$ ($A_u := N(u) \cap X$, $|A_u| = k + 1$). Then:
1. **(Non-Singleton Contact Cost):** Whenever $e(A_u, B_s) \ge 1$ or $N(u) \cap V(Q) \ne \emptyset$,
   $$2\,e(A_u, B_s) + e_s \ge k + 2,$$
   so in particular $e(A_u, B_s) + e_s \ge \lceil (k + 2)/2 \rceil$ (e.g., $\ge 3$ for $k \in \{3, 4\}$). Consequently, if $e(A_u, B_s) = 0$ then $N(u) \cap V(Q) = \emptyset$ (as $e_s \le k - 2$).
2. **(Zero-Contact Anti-Separation for $p_1 \sim p_2$):** If $e(A_u, B_s) = 0$ and $|V(Q)| = 2$ ($p_1 \sim p_2$), then $S_u := \{u\} \cup A_u$ and $T_s := \{p_1, p_2\} \cup L_1 \cup L_2$ are vertex-disjoint and anticomplete. Let $R$ be a shortest path between $S_u$ and $T_s$ with internal path $R_{\mathrm{int}}$ ($|R_{\mathrm{int}}| \ge 1$, ends $z_1$ next to $S_u$ and $z_2$ next to $T_s$):
   - If $z_2$ is not adjacent to both $p_1$ and $p_2$, then $e_s \ge 2|R_{\mathrm{int}}| \ge 2$.
   - If $z_2$ is adjacent to both $p_1$ and $p_2$, then
     $$|N(z_1) \cap A_u| \ge 3|R_{\mathrm{int}}| + 2\,\mathbf{1}_{z_1 \not\sim u} - e_s.$$
   In particular, at $k = 4$ with $e_s = 0$, we must have $|R_{\mathrm{int}}| = 1$ ($\mathrm{dist}(S_u, T_s) = 2$) and $z_1 = z_2$ is a portal with $|N(z_1) \cap A_u| \ge 3$.

**Proof.** (1) Write $m_i := |L_i \cap A_u|$ ($m_s := m_1 + m_2 = e(A_u, B_s)$). If $N(u) \cap V(Q) = \emptyset$ and $m_s \ge 1$ (WLOG $x \in L_1 \cap A_u$), then $\{u, x\} \cup V(Q) \cup (A_u \setminus (L_1 \cup L_2)) \cup (L_1 \setminus A_u) \cup (L_2 \setminus A_u)$ is an induced tree of order $2 + |V(Q)| + (k + 1 - m_s) + (k - e_s - m_s) \le k + 2$, giving $2m_s + e_s \ge k + 1 + |V(Q)| \ge k + 3$. If $u$ has a unique neighbor in $V(Q)$, then $\{u\} \cup V(Q) \cup (A_u \setminus (L_1 \cup L_2)) \cup (L_1 \setminus A_u) \cup (L_2 \setminus A_u)$ is an induced tree giving $2m_s + e_s \ge k + |V(Q)| \ge k + 2$. If $u$ has $\ge 2$ neighbors in $V(Q)$, let $q_1$ (resp. $q_2$) be the first (resp. last) neighbor of $u$ along $Q$, with subpaths $Q_1$ ($p_1$ to $q_1$) and $Q_2$ ($q_2$ to $p_2$); the two induced trees $\{u\} \cup V(Q_i) \cup (A_u \setminus L_i) \cup (L_i \setminus A_u)$ ($i = 1, 2$) give $2m_i \ge |L_i| + |V(Q_i)| \ge |L_i| + 1$, and summing yields $2m_s + e_s \ge k + 2$.
(2) By (1), $N(u) \cap V(Q) = \emptyset$, so $S_u$ and $T_s$ are anticomplete. Let $a_{z_1} := |N(z_1) \cap A_u|$ and $b_i := |N(z_2) \cap L_i|$. The tree $T^* := R_{\mathrm{int}} \cup (N(z_1) \cap A_u) \cup (N(z_2) \cap (L_1 \cup L_2))$ gives $a_{z_1} + b_1 + b_2 \le k + 2 - |R_{\mathrm{int}}|$. If $z_2$ does not see both $p_1$ and $p_2$, attaching a shortest path from $z_1$ to $u$ (in $S_u$) plus $A_u \setminus N(z_1)$ and a shortest path from $z_2$ to $\{p_1, p_2\}$ plus $\{p_1, p_2\} \cup ((L_1 \cup L_2) \setminus N(z_2))$ gives an induced tree of order $\ge |R_{\mathrm{int}}| + 1 + (k + 1 - a_{z_1}) + 2 + (k - e_s - b_1 - b_2) \le k + 2$; adding $|T^*|$ forces $e_s \ge 2|R_{\mathrm{int}}| \ge 2$. If $z_2 \sim p_1, p_2$, keeping $p_1$ (resp. $p_2$) separately gives two induced trees $T_1, T_2$ with $|R_{\mathrm{int}}| + \mathbf{1}_{z_1 \not\sim u} + |L_i| + 1 \le a_{z_1} + b_i$ ($i = 1, 2$); summing $T_1 + T_2$ and subtracting $T^*$ yields $a_{z_1} \ge 3|R_{\mathrm{int}}| + 2\,\mathbf{1}_{z_1 \not\sim u} - e_s$. $\square$

**Theorem 5g (Independent-$X$ Collapse at $k = 4$: Exact Cap $a \in \{4, 5\}$ & Deficit $\sum e_s \le 1$).** Let $G$ be a non-traceable graph with $\kappa(G) = 4$, $\mathrm{tree}(G) \le 6$, and independent Pósa-reachable endpoint set $X$ in a minimum-cycle spanning cover $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$). Then:
1. **$a \in \{4, 5\}$** ($a = 6$ and $a = 7$ are impossible).
2. **$\sum_{s \in B} e_s \le a - 4 \le 1$**, so at most one gap in $B$ has $e_s = 1$, every other gap has $e_s = 0$, and every non-singleton gap has $|V(Q)| \in \{2, 3\}$ (with $p_1 \sim p_2$ for all non-singleton gaps and $d_G(x) = 4$ for all $x \in X$ when $a = 4$).
3. Every singleton gap $s \in B$ touching $C_1$ satisfies $e(A_u, s) \ge 2$ for every $u \in A$, and the number of singleton gaps in $N(C_1)$ is at most **$1$** (if $a = 5$) or at most **$2$** (if $a = 4$).

**Proof.** Write $R(u) := \sum_{s \in B} (e(A_u, s) + e_s) \le 14 - 2a$ (Proposition 5e(1)). First observe two general facts for any non-singleton gap $B_s$ with $e(A_u, B_s) = 0$ for all $u \in A$ and $e_s \in \{0, 1\}$, choosing $u \in A$ and $R$ minimizing $\mathrm{dist}(S_u, T_s)$:
- By minimality of $\mathrm{dist}(S_u, T_s)$, if $|R_{\mathrm{int}}| \ge 2$ then $z_1 \notin A$ (else $\mathrm{dist}(S_{z_1}, T_s) \le |R_{\mathrm{int}}| < \mathrm{dist}(S_u, T_s)$). Moreover, whenever $|N(z_1) \cap A_u| \ge 2$, $z_1$ cannot lie in $X$ (independent), $V(C_1)$ (misses $X$), a gap interior (misses $X$), or $V(T_s)$ (disjoint from $R_{\mathrm{int}}$), so $z_1$ is either in $A$ or is a portal of some gap in $B \setminus \{B_s\}$.
- If $|V(Q)| = 2$ ($p_1 \sim p_2$), Proposition 5f(2) forces $z_2 \sim p_1, p_2$ and $|N(z_1) \cap A_u| \ge 3 - e_s$. If $|V(Q)| = 3$ ($p_1 - q - p_2$, forcing $e_s = 1$), then: (i) if $z_2$ sees at most one vertex of $Q$ (either one vertex of $Q$, or zero vertices of $Q$ entering through a leaf $y \in L_1 \cup L_2$), adding $|T^*| + |T|$ gives $2|R_{\mathrm{int}}| + 12 \le 12$ (or $+13 \le 12$) ($\bot$); (ii) if $z_2 \sim p_1, p_2$ (regardless of $z_2 \sim q$), dropping $q$ keeps $\{z_2, p_1, p_2\} \cup ((L_1 \cup L_2) \setminus N(z_2))$ as an induced tree, giving $2|R_{\mathrm{int}}| + 11 \le 12$ ($\bot$); (iii) if $z_2$ sees $q$ and one portal (say $p_1$), the two trees $T_1$ (keeping $p_1$) and $T_2$ (keeping $q - p_2$) minus $T^*$ give $|N(z_1) \cap A_u| \ge 3|R_{\mathrm{int}}| + 2\,\mathbf{1}_{z_1 \not\sim u} \ge 3$.

Now we rule out $a = 7$ and $a = 6$:
- **$a = 7$ ($R(u) = 0$ for all $u \in A$):** Pick any gap $s \in B$ touching $C_1$. It cannot be a singleton (Proposition 5e(2) gives $R(u) \ge 2$), so it is a non-singleton with $e_s = 0$ and $e(A_u, s) = 0$ for all $u \in A$. The min-distance vertex $z_1$ has $|N(z_1) \cap A_u| \ge 3$: if $z_1 \in B$ then $R(u) \ge 3 > 0$; if $z_1 \in A$ then $|R_{\mathrm{int}}| = 1$ so $z_1 \sim p_1, p_2$, whence Proposition 5f(1) gives $R(z_1) \ge 3 > 0$, contradiction.
- **$a = 6$ ($R(u) \le 2$ for all $u \in A$, $\sum e_s \le 2$):** No non-singleton gap $B_s$ can have $e(A_u, B_s) \ge 1$ (Proposition 5f(1) gives $\ge 3 > 2$), nor $e_s = 0$ (gives $z_1$ with $R(u) \ge 3$ or $R(z_1) \ge 3$), nor $e_s = 1$ (if $z_1 \in B$ then $R(u) \ge 2 + e_s = 3 > 2$; if $z_1 \in A$ then $|R_{\mathrm{int}}| = 1$ and Proposition 5f(1) gives $R(z_1) \ge 4 > 2$). Since $N(C_1)$ cannot be all singletons (Proposition 5e(3)) and a singleton ($\ge 2$) plus a non-singleton with $e_s = 2$ gives $R(u) \ge 4 > 2$, $N(C_1)$ must lie in a single non-singleton gap $B_s$ with $e_s = 2$. This exhausts both $\sum e_s \le 2$ (forcing $\sum_{x \in X} \sigma_x = 0$, so $d_G(x) = 4$ for all $x \in X$) and $R(u) \le 2$ (forcing $e(A_u, s') = 0$ for all $u \in A, s' \in B$). Thus $X_A := \bigcup_{u \in A} A_u$ has all its neighbors in $A$, giving $4|X_A| = e(A, X_A) = 6 \times 5 = 30$, contradicting $4 \nmid 30$.

Thus $a \in \{4, 5\}$, giving (1) and (2). For (3), since $e_s \le 1$ everywhere, Proposition 5e(2) forces $e(A_u, s) \ge 2$ for every singleton $s \in B \cap N(C_1)$ and every $u \in A$. If $a = 5$ ($R(u) \le 4$) had $2$ singletons $s_1, s_2$ in $N(C_1)$, or $a = 4$ ($R(u) \le 6$) had $3$ singletons $s_1, s_2, s_3$ in $N(C_1)$, they would exhaust $R(u)$ for every $u \in A$, forcing $e_s = 0$ everywhere and $e(A_u, B_s) = 0$ on the mandatory non-singleton gap $B_s$ touching $C_1$ (as $|N(C_1)| \ge 4$); the min-distance vertex $z_1$ with $|N(z_1) \cap A_u| \ge 3$ then pushes $R(u)$ or $R(z_1)$ strictly above $4$ (for $a = 5$) or $6$ (for $a = 4$), contradiction. $\square$

**Proposition 5h (All-or-Nothing Non-Singleton Gap Dichotomy, All $k \ge 3$).** Under the hypotheses of Proposition 5e (arbitrary non-traceable graph with $\kappa(G) = k \ge 3$, $\mathrm{tree}(G) \le k + 2$, and independent $X$), let $B_s \in B$ be **any** non-singleton gap ($|B_s| \ge 2$) with deficit $e_s \in \{0, 1\}$ (which at $k = 4$ holds for **every** non-singleton gap in the entire graph by Theorem 5g). Then **either**:
- **(Type HIT):** $e(A_v, B_s) \ge \lceil (k + 2 - e_s)/2 \rceil$ for **every** $v \in A$, **or**
- **(Type MISS):** $e(A_v, B_s) = 0$ for **every** $v \in A$ (so $N(B_s) \cap X$ is completely disjoint from $X_A := \bigcup_{v \in A} A_v$, and the min-distance vertex $z_1$ of Proposition 5f(2) must lie strictly in $B$).

In particular, at $k = 4$ with $a = 5$, there is at most **one** Type HIT non-singleton gap in the entire graph, and it cannot coexist with any singleton gap touching $C_1$ ($3 + 2 = 5 > 4$).

**Proof.** Suppose $e(A_u, B_s) \ge 1$ for some $u \in A$, and write $L_s := N(B_s) \cap X$. By Proposition 5f(1), $|L_s \cap A_u| \ge \lceil (k + 2 - e_s)/2 \rceil$. For any other $v \in A$, Proposition 5d(2) gives $|A_u \cap A_v| \ge \lceil (k + 2)/2 \rceil$. Since both $L_s \cap A_u$ and $A_u \cap A_v$ lie inside the $(k + 1)$-set $A_u$ and $e_s \in \{0, 1\}$,
$$|L_s \cap A_v| \ge |L_s \cap A_u \cap A_v| \ge \lceil (k + 2 - e_s)/2 \rceil + \lceil (k + 2)/2 \rceil - (k + 1) \ge (k + 2) - (k + 1) = 1.$$
Thus $e(A_v, B_s) \ge 1$, so Proposition 5f(1) forces $e(A_v, B_s) \ge \lceil (k + 2 - e_s)/2 \rceil$ for every $v \in A$. In the Type MISS case, if $z_1 \in A$ then minimality of $\mathrm{dist}(S_u, T_s)$ forces $|R_{\mathrm{int}}| = 1$ so $z_1$ sees $V(Q)$, contradicting Proposition 5f(1) since $e(A_{z_1}, B_s) = 0$. $\square$

**Theorem 5i (General-$k$ Type-HIT Cap & Rigid Collapse of $k = 4, a = 5$).** Under the hypotheses of Proposition 5e (arbitrary non-traceable graph with $\kappa(G) = k \ge 3$, $\mathrm{tree}(G) \le k + 2$, and independent $X$):
1. **(General-$k$ Type-HIT Cap, All $k \ge 3$):** If any Type HIT non-singleton gap $B_1$ with deficit $e_1 \in \{0, 1\}$ exists, then
   $$a\big(\lceil (k + 2 - e_1)/2 \rceil - 1\big) \le (k - e_1)(k - 1) - k - e_1.$$
   In particular:
   - For **$k = 3$**: **zero** Type HIT gaps exist ($2a \le 3$ for $e_1 = 0$, $a \le 0$ for $e_1 = 1$).
   - For **$k = 4$**: **zero** Type HIT gaps exist with $e_1 = 1$ ($2a \le 4$), **zero** Type HIT gaps exist when $a = 5$ ($2a \le 8 \implies a \le 4$), and at $a = 4, e_1 = 0$ exact equality $12 = 12$ forces every $x \in N(B_1) \cap X$ to have $3$ neighbors in $A$, $1$ in $B_1$, and $0$ in every other gap $B \setminus \{B_1\}$.
   - For **$k = 5$**: $e_1 = 0$ Type HIT gaps require $a = 5$ ($3a \le 15$).
2. **(Complete Elimination of $e_s = 0$ and $|V(Q)| = 3$ Non-Singleton Gaps at $k = 4, a = 5$):** In any Independent-$X$ counterexample at $k = 4$ with $a = 5$, **every** vertex $x \in X$ has $d_G(x) = 4$, and there is **exactly one** non-singleton gap $B_s$ in the entire graph — which must be Type MISS with $e_s = 1$, $|V(Q)| = 2$ ($p_1 \sim p_2$), $|N(B_s) \cap X| = 3$, and $N(C_1) \subseteq B_s \cup \{s_0\}$ for a single singleton gap $s_0 \in B$ with $s_0 \sim p_1, p_2$.

**Proof.** (1) Let $L_1 := N(B_1) \cap X$ ($|L_1| = k - e_1$). By Proposition 5h, $e(A, L_1) \ge a \cdot \lceil (k + 2 - e_1)/2 \rceil$. On the other hand, each $x \in L_1$ has at least one neighbor in $B_1$, so $|N(x) \cap A| \le d_G(x) - 1 = (k - 1) + \sigma_x$. Summing over $L_1$ and using $\sum_{x \in L_1} \sigma_x \le \sum_{x \in X} \sigma_x \le a - k - e_1$ gives
$$a \cdot \lceil (k + 2 - e_1)/2 \rceil \le e(A, L_1) \le (k - e_1)(k - 1) + (a - k - e_1),$$
rearranging to the claimed bound.
(2) At $k = 4, a = 5$, part (1) eliminates all Type HIT non-singleton gaps, so every non-singleton gap $B_s$ is Type MISS. Suppose $B_s$ has $e_s = 0$ (so $|V(Q)| = 2$) or $e_s = 1$ with $|V(Q)| = 3$. Choosing $u \in A$ minimizing $\mathrm{dist}(S_u, T_s)$, Proposition 5h places $z_1 \in B$, and since no Type HIT gap exists, $z_1 = s_0$ must be a singleton gap in $B$ (so $|N(s_0) \cap X| \le 4$). By Proposition 5f(2) (for $e_s = 0$) and Theorem 5g (for $e_s = 1, |V(Q)| = 3$), $|N(s_0) \cap A_u| \ge 3|R_{\mathrm{int}}| + 2\,\mathbf{1}_{s_0 \not\sim u}$, forcing $|R_{\mathrm{int}}| = 1$ ($s_0 = z_1 = z_2$ adjacent to $T_s$) and $|N(s_0) \cap A_u| \ge 3$. For every $v \in A$, $|A_u \cap A_v| \ge 3$ inside the $5$-set $A_u$ gives $|N(s_0) \cap A_v| \ge 3 + 3 - 5 = 1$, so $s_0$ is also a length-$2$ path between $S_v$ and $T_s$. Applying the same $|R_{\mathrm{int}}| = 1$ bound to $(v, T_s)$ yields $|N(s_0) \cap A_v| \ge 3$ for all $5$ vertices $v \in A$. Double counting $e(A, L_{s_0})$ ($L_{s_0} := N(s_0) \cap X$, $|L_{s_0}| \le 4$) then gives
$$15 \le \sum_{v \in A} |L_{s_0} \cap A_v| = e(A, L_{s_0}) \le 3|L_{s_0}| + \sum_{x \in L_{s_0}} \sigma_x \le 12 + 1 = 13,$$
contradiction. Since at least one non-singleton gap must touch $C_1$ (Proposition 5e(3)) and $\sum_{s \in B} e_s \le 1$ (Theorem 5g), there is a unique non-singleton gap $B_s$ in $G$, with $e_s = 1$, $|V(Q)| = 2$, and $\sum_{x \in X} \sigma_x = 0$. For this $B_s$, Proposition 5f(2) on the min-distance vertex $s_0 = z_1 \in B$ gives $|N(s_0) \cap A_u| \ge 3|R_{\mathrm{int}}| - 1$; since $|N(s_0) \cap X| \le 4$, this forces $|R_{\mathrm{int}}| = 1$ ($s_0 \sim p_1, p_2$) and $e(A_u, s_0) \ge 2$. Any singleton $s_1 \in N(C_1)$ other than $s_0$ would satisfy $e(A_u, s_1) \ge 2$ (Theorem 5g(3)), pushing $R(u) \ge e(A_u, s_1) + e(A_u, s_0) + e_s \ge 2 + 2 + 1 = 5 > 4$, so $N(C_1) \subseteq B_s \cup \{s_0\}$. $\square$

**Theorem 5j (No Independent-$X$ Counterexample for $\kappa \in \{3, 4, 5\}$ — Complete Pure-Human Proof).** Let $G$ be a non-traceable graph with $\kappa(G) = k \in \{3, 4, 5\}$ and $\mathrm{tree}(G) \le k + 2$, and let $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$) be a minimum-cycle spanning cover from $G + z$. Then the Pósa-reachable endpoint set $X$ of $P$ **cannot be independent**.

**Proof.** Suppose for contradiction that $X$ is independent. We first establish two general-$k$ facts (holding for all $k \ge 3$):

1. *(Zero-Deficit Singleton Overlap)* For every $u \in A$ ($|A_u| = k + 1$) and every singleton gap $s' \in B$ with $e_{s'} = 0$ (so $|L_{s'}| = k$, where $L_{s'} := N(s') \cap X$), we have **$e(A_u, s') \ge \lceil (k + 1)/2 \rceil$**.
   *Proof:* If $e(A_u, s') = 0$, then $u \not\sim s'$ (else $\{u, s'\} \cup A_u \cup L_{s'}$ is an induced double-star of order $2k + 3 > k + 2$), so $S_u = \{u\} \cup A_u$ and $S_{s'} = \{s'\} \cup L_{s'}$ are vertex-disjoint and anticomplete, contradicting Proposition 2e: $(k + 1) + k \le 2k$. Thus $m := |A_u \cap L_{s'}| \ge 1$. If $u \sim s'$, $\{u, s'\} \cup (A_u \triangle L_{s'})$ has order $2k + 3 - 2m \le k + 2 \implies 2m \ge k + 1$; if $u \not\sim s'$, picking $x \in A_u \cap L_{s'}$ gives $\{u, x, s'\} \cup (A_u \triangle L_{s'})$ of order $2k + 4 - 2m \le k + 2 \implies 2m \ge k + 2$.

2. *(Vertex-Cut Barrier $S^*$)* Let $X_A := \bigcup_{v \in A} A_v$, $B_{\mathrm{touch}} := \{s \in B : e(X_A, s) \ge 1\}$, and $S^* := \bigcup_{s \in B_{\mathrm{touch}}} \mathrm{portals}(s)$. Then **$N_G(A \cup X_A) \subseteq S^*$**, so $S^*$ separates $A \cup X_A$ from $V(C_1)$ and $k$-connectivity forces **$|S^*| \ge k$**.
   *Proof:* No $x \in X_A$ sees $X \setminus X_A$ ($X$ independent), $V(C_1)$ ($X$ misses $C_1$), gap interiors (miss $X$), or portals of $B \setminus B_{\mathrm{touch}}$ (by definition of $B_{\mathrm{touch}}$). No $u \in A$ sees $X \setminus X_A$ (by definition of $X_A$), $V(C_1)$ or gap interiors (any vertex missing $X$ creates $K_{1, k+2}$ with $\{u\} \cup A_u$), portals of non-singletons in $B \setminus B_{\mathrm{touch}}$ (Proposition 5f(1)), or singletons $s \in B \setminus B_{\mathrm{touch}}$ (else $\{u, s\} \cup A_u \cup L_s$ is an induced double-star of order $2k + 3 - e_s \le k + 2 \implies e_s \ge k + 1$, impossible since $e_s \le k$).

Now we eliminate $k = 3, 4, 5$ in turn (fixing any $u \in A$ and writing $R(u) := \sum_{s \in B} (e(A_u, s) + e_s)$):

- **$k = 3$ ($a \in \{3, 4\}$ by Prop 5e(1); zero Type HIT non-singletons by Thm 5i(1)):**
  - If $a = 4$: $R(u) = 0$, so every $s \in B_{\mathrm{touch}}$ must have $e_s = 0$ and $e(A_u, s) = 0$, impossible by (1) and Prop 5h; hence $|S^*| = 0 < 3$.
  - If $a = 3$: $e_s = 0$ everywhere and $R(u) \le 2$; each singleton in $B_{\mathrm{touch}}$ contributes $\ge 2$ by (1), so $|B_{\mathrm{touch}}| \le 1$ and $|S^*| \le 1 < 3$.

- **$k = 4$ ($a \in \{4, 5\}$ by Thm 5g):**
  - If $a = 5$: By Theorem 5i(2), $d_G(x) = 4$ for all $x \in X$, and there is a unique non-singleton gap $B_s$ (Type MISS, $e_s = 1$, $|L_s| = 3$), with all other gaps in $B$ being zero-deficit singletons. Any $y \in L_s$ has $0$ neighbors in $A$ and $1$ in $B_s$, hence $3$ distinct zero-deficit singleton neighbors $s_1, s_2, s_3 \in B \setminus \{B_s\}$. By (1), each $s_i$ has $e(A_u, s_i) \ge 3$, giving $R(u) \ge 3 + 3 + 3 + 1 = 10 > 4$, contradiction.
  - If $a = 4$: $e_s = 0$ everywhere and $R(u) \le 6$. By (1) and Prop 5h, every $s \in B_{\mathrm{touch}}$ contributes $\ge 3$ to $R(u)$, so $|B_{\mathrm{touch}}| \le 2$. Since $|S^*| \ge 4$ by (2) and each gap has at most $2$ portals, $B_{\mathrm{touch}}$ must consist of two Type HIT non-singleton gaps $B_1, B_2$. By Theorem 5i(1), every $x \in L_{B_1}$ ($4$ vertices) has $3$ neighbors in $A$, $1$ in $B_1$, and $0$ in $B_2$, and symmetrically for $L_{B_2}$. Thus $L_{B_1} \cap L_{B_2} = \emptyset$, forcing $20 = \sum_{v \in A} |A_v| = \sum_{x \in X_A} m_A(x) \ge 4(3) + 4(3) = 24$, contradiction.

- **$k = 5$ ($a \in \{5, 6, 7\}$ by Prop 5e(1), since $3(a - 1) + R(u) \le 20$):**
  - If $a = 7$ ($R(u) \le 2$): No $e_s = 0$ gap lies in $B_{\mathrm{touch}}$ (by (1) and Prop 5h, they contribute $\ge 3$ or $\ge 4$ to $R(u)$). Thus every $s \in B_{\mathrm{touch}}$ has $e_s \ge 1$, giving $|B_{\mathrm{touch}}| \le \sum_{s \in B_{\mathrm{touch}}} e_s \le R(u) \le 2$, so $|S^*| \le 2|B_{\mathrm{touch}}| \le 4 < 5$.
  - If $a = 6$ ($R(u) \le 5$, $\sum_{s \in B} e_s \le 1$): By Theorem 5i(1), zero Type HIT non-singletons exist ($3(6) > 15$ for $e_1 = 0$; $2(6) > 10$ for $e_1 = 1$). Thus $B_{\mathrm{touch}}$ consists only of singletons: at most one with $e_s = 1$ (contributing $\ge 1$) and at most one with $e_s = 0$ (contributing $\ge 3$ by (1)), giving $|S^*| = |B_{\mathrm{touch}}| \le 2 < 5$.
  - If $a = 5$ ($R(u) \le 8$, $e_s = 0$ everywhere): Let $n_1$ (resp. $n_2$) be the number of singletons (resp. Type HIT non-singletons) in $B_{\mathrm{touch}}$. By (1) and Prop 5h, $3 n_1 + 4 n_2 \le R(u) \le 8$, whence $|S^*| = n_1 + 2 n_2 \le 4 < 5$. $\square$

**Corollary 5k (Breaking into Non-Independent $X$: Every Chordal Counterexample at $k \in \{3, 4, 5\}$ Must Have an Induced $P_3$ Inside $G[X]$).** Let $G$ be a non-traceable **chordal** graph with $\kappa(G) = k \in \{3, 4, 5\}$ and $\mathrm{tree}(G) \le k + 2$, and let $P \cup C_1 \cup \dots \cup C_r$ ($r \ge 1$) be a minimum-cycle spanning cover from $G + z$. Then the Pósa-reachable endpoint subgraph $G[X]$ **cannot** be a disjoint union of cliques ($P_3$-free) — equivalently, $G[X]$ must contain an induced $P_3$.

**Proof.** Suppose every connected component $H_1, \dots, H_q$ of $G[X]$ is a clique. By Torcivia's Block Invariance Lemma (`lem:f-inv`), every clique component has $b_j = 1$ block on $P$, giving $m = q - 1$ intervals. By Lemma 3e-0 (chordality), $r_j = 0$ for every $j$, so every $H_j$ meets $d_{\mathrm{int}}(H_j) = n_j \ge k$ distinct intervals and the two portals of every non-singleton interval meet disjoint sets of components. Replacing vertices $x \in X$ by components $H_j$, $A_u$ by $\mathcal{H}(u)$ (picking one representative $x_j \in N(u) \cap H_j$ per component to form an independent leaf set), $X_A$ by $V(\mathcal{H}_A) := \bigcup_{j \in \mathcal{H}_A} V(H_j)$, and $d_G(x) \ge k$ by $n_j \ge k$:
- Every tree bound in Propositions 5d–5h and Theorems 5g, 5i, 5j transfers verbatim (for $u \not\sim v$, a shortest path through a common clique component $H_j$ has length $2$ or $3$, only strengthening the tree order; and in Proposition 5f(2) / Theorem 5g, any vertex $z_1$ with $|N(z_1) \cap \{x_j : j \in \mathcal{H}(u)\}| \ge 2$ cannot lie inside any component $H_j$ of $G[X]$, since distinct components are anticomplete, so $z_1$ must still be a portal in $A$ or $B \setminus \{B_s\}$).
- The vertex-cut barrier $S^* = \bigcup_{s \in B_{\mathrm{touch}}} \mathrm{portals}(s)$ separates $A \cup V(\mathcal{H}_A)$ from $V(C_1)$, giving $|S^*| \ge k$.
- Every case of Theorem 5j ($k = 3, 4, 5$) then yields the exact same contradiction (including $k = 4, a = 5$, where any $H_j \in \mathcal{H}(B_s)$ has $n_j = 4$, $0$ neighbors in $A$, and $1$ portal in $B_s$ by $r_j = 0$, hence $3$ distinct zero-deficit singleton neighbors in $B \setminus \{B_s\}$). $\square$

---

## 6. Partial Progress on the $\kappa(G) = 3$ Case *(Incomplete — Open)*

Let $G$ be a $3$-connected non-traceable graph with $\mathrm{tree}(G) \le 5$ (forbidding all six $6$-vertex trees: $P_6, K_{1,5}, S_{3,1}, S_{2,2}, B_{3,2}, T_{1,2,2}$), $P = v_1 - \dots - v_\ell$ a longest path, $C$ a component of $G - V(P)$, and $N_P(C) = \{u_1 < \dots < u_t\}$ ($t \ge 3$). Whenever $v_1 \sim u_j$ ($j \ge 2$), $S := \{u_j, u_j^-, u_j^+, v_1, w\}$ ($w \in N_C(u_j)$) is a **saturated** induced $K_{1,4}$ (order $5 = \mathrm{tree}(G)$).

1. **Lemma K3-1 (Universal $C$-Attachment & Clique $C$, 4 lines):** If $v_1 \sim u_j$ ($j \ge 2$), then $u_j$ is adjacent to every vertex of $C$ (else $S \cup \{x\}$ is an induced $S_{3,1}$) and $C$ is a clique (else $\{u_j, u_j^-, u_j^+, v_1, w_1, w_2\}$ is an induced $K_{1,5}$).
2. **Theorem K3-A (Right-Bridge Locking Lemma):** If $v_1 \sim u_j$ ($j \ge 2$), then for every $i \ge 2$ with $i \notin \{j - 1, j\}$, $u_i^- \not\sim u_i^+$, $N(u_i^+) \cap S_i = \emptyset$, and $u_i^- \sim u_j, u_j^+$, $u_i \sim u_j^+$; for $i = 1$ ($j \ge 3$), $u_1^- \not\sim u_1^+, u_j^+$, $N(u_1^+) \cap S_1 = \emptyset$, and $u_1^- \sim u_j, v_1$.
3. **Theorem K3-C (Radius-2 Domination of Saturated $K_{1,4}$, 6 lines):** For any induced $K_{1,4} = \{u, a, b, c, w\}$ centered at $u$ in a graph with $\mathrm{tree}(G) \le 5$ and any induced subgraph $H \subseteq G - \{w\}$ containing $\{u, a, b, c\}$ with $N_H(w) \subseteq \{u\}$, every vertex in the component of $\{u, a, b, c\}$ in $H$ lies at **distance $\le 2$** from $\{u, a, b, c\}$ in $H$ (a shortest path of length $\ge 3$ forces $S_{3,1}$ or $B_{3,2}$).
4. **Lemma K3-5 (No Simultaneous Middle Attachments, 12 lines):** It is impossible to have $v_1 \sim u_j$ and $v_\ell \sim u_m$ for any two middle attachments $2 \le j, m \le t - 1$ ($j = m$ gives $K_{1,5}$; $j < m$ and $m < j$ force $S_{2,2}$ if $u_j \sim u_m$ and $B_{3,2}$ if $u_j \not\sim u_m$).
5. **Theorem K3-B (No Middle Distant Attachment, $k = 3$):** For every $2 \le j \le t - 1$,
   $$v_1 \not\sim u_j \quad \text{and} \quad v_\ell \not\sim u_j.$$
   *Proof:* Assuming $v_1 \sim u_j$, Lemma K3-5 gives $N(v_\ell) \cap (S \cup C) = \emptyset$. Taking a shortest path $Q$ from $v_\ell$ to $S \cup C$ in $G - \{u_1, u_t\}$ ($3$-connectivity), the last vertex $r$ before $S \cup C$ cannot be any middle $u_m$ (forces $S_{3,1}, B_{3,2},$ or $P_6$), so Theorem K3-C forces $v_\ell \sim r$ with $r \in V(P) \setminus \{v_1, v_\ell\}$. Exhaustive backtracking over all $16$ degeneracy combinations and both $w \sim u_1, w \not\sim u_1$ yields $0$ surviving configurations across all $4$ segments. $\square$
6. **Theorem K3-L2 (Full $k = 3$ No-Distant-Attachment Lemma):** For **every** $3$-connected non-traceable graph with $\mathrm{tree}(G) \le 5$, every longest path $P$, and every component $C$ of $G - V(P)$ with $N_P(C) = \{u_1 < \dots < u_t\}$ ($t \ge 3$):
   $$v_1 \not\sim u_j, u_j^-, u_j^+ \quad (\forall j \ge 2) \qquad \text{and} \qquad v_\ell \not\sim u_i, u_i^-, u_i^+ \quad (\forall i \le t - 1).$$
   *Proof (closing $v_1 \sim u_t$):* By Theorem K3-B on $P$ and on the Pósa-rotated path $P' = u_t^- \dots v_1 - u_t - u_t^+ \dots v_\ell$, we have $v_1, v_\ell \not\sim u_m$ ($2 \le m \le t - 1$) and $u_t^-, v_\ell \not\sim u_i$ ($1 \le i \le t - 2$). Take $w \in N_C(u_1)$ (so $w \sim u_t$ by Lemma K3-1) and $S = \{u_t, u_t^-, u_t^+, v_1, w\}$. By Theorem K3-A ($i = 1$), $N(u_1^+) \cap (S \cup C) = \emptyset$. Take a shortest path $Q$ from $u_1^+$ to $S \cup C$ in $G - \{u_1, u_{t-1}\}$ ($3$-connectivity), with last vertex $r$ before $S \cup C$:
   - $r$ cannot be any $u_m$ ($2 \le m \le t - 2$): Theorem K3-A gives $u_m^- \sim u_t^+$, so $u_1^+ \not\sim u_m$ (else $v_\ell \dots u_t^+ - u_m^- \dots u_1^+ - u_m \dots u_t^- - u_t - v_1 \dots u_1 - w$ has length $\ell + 1$), forcing $\ge 2$ vertices before $u_m$ and the same $S_{3,1}/B_{3,2}/P_6$ contradiction as Theorem K3-B.
   - Thus $r \notin C \cup N_P(C)$, so Theorem K3-C forces $r \sim u_1^+$, $r \in V(P) \setminus \{v_1, v_\ell\}$, $r^-, r^+ \notin N_P(C)$, and $r^- \not\sim r^+$ (Lemma B). Exhaustive backtracking over all $16$ degeneracy combinations (non-degenerate `0/247` across all 4 segments, and `0` survivors in all 15 degenerate cases) completes the proof. $\square$
7. **Strong Theorem K3-L4 (No Common Neighbor of $v_1, v_\ell$ Adjacent to $N_P(C)$, Non-Degenerate Core):** For any $r \in V(P) \setminus \{v_1, v_\ell\}$ with $v_1 \sim r \sim v_\ell$ (forcing $r^- \not\sim r^+$ and $r^- \not\sim v_\ell, r^+ \not\sim v_1$ via Pósa rotations $P_1, P_2$), exhaustive backtracking over both $q = 1$ and $q = 2$ yields **$0$ solutions** for $r \sim u_m$ (any middle $2 \le m \le t - 1$), $r \sim u_1, u_t$, and $r \sim u_t$ alone. Thus **no common neighbor of $v_1$ and $v_\ell$ can be adjacent to any vertex of $N_P(C)$**.
   - **Consequence:** For length-3 shortest paths $R_1 = v_1 - r_1 - u_j - w_1$ ($j \ge 3$) and $R_2 = v_\ell - r_2 - u_i - w_2$ ($i \le t - 2$), **$r_1 \ne r_2$, $v_\ell \not\sim r_1$, and $v_1 \not\sim r_2$ are forced**.
   - **Non-Circular Corollary K3-L4b:** Applying Strong Theorem K3-L4 to the Pósa-rotated longest paths $P_1$ (endpoints $r_1^-, v_\ell$) and $P_2$ (endpoints $v_1, r_2^+$) forces **$r_1^- \not\sim r_2$ and $r_2^+ \not\sim r_1$**.
   - **Case B ($r_1 \ne r_2$, $p_1 = p_2 = 1$):** $r_1 \sim r_2$ is forced (1-line E-tree $T_{1,2,2}$ on $\{v_1, r_1, u_m, r_2, v_\ell, w\}$ when $u_i = u_j = u_m$; $0$ solutions with $r_1 \not\sim r_2$ for $u_i \ne u_j$ with $q = 2$, both middle, or $i = 1, j = t$ with $v_1 \not\sim u_1, v_\ell \not\sim u_t$). Moreover, **$r_1 < r_2$ is universally forced** across all of Case B ($0$ survivors for all $3/3$ orderings with $r_2 < r_1$ when $u_i = u_j$, and all $12/12$ orderings with $r_2 < r_1$ when $u_i \ne u_j$). For $u_i \ne u_j$ (both middle) with $q = 2$, **all $24/24$ orderings are completely killed ($0$ survivors)** once $u_i^+, u_j^+$ are placed. For $u_i = u_j = u_m$, **5 of 6 orderings are completely killed** (`r1 < r2 < um` and `um < r1 < r2` yield $0$ survivors upon placing the second $3$-connectivity bridge $r'_1$ with $(r'_1)^-$ on $P$), leaving only `r1 < um < r2` ($q = 1$), where every $r \in B_1 := N(v_1) \cap N(u_m)$ satisfies **$r < u_m$**, every $s \in B_2 := N(v_\ell) \cap N(u_m)$ satisfies **$u_m < s$**, and **$B_1$ and $B_2$ are completely joined** (forming a complete-join bridge core $B_1 \cup B_2 \cup \{u_m\}$ separating $v_1, v_\ell, C$).
8. **Lemma K3-P2 & Theorem K3-P5Dom (Length-4 Bridge $p = 2$, Saturated $P_5$):**
   - If a shortest path $R_1 = v_1 - r_1 - r_2 - u_j - w$ ($j \ge 3$) in $G - \{u_1, u_2\}$ has length $4$, then $R_1$ is a saturated $P_5$, forcing **$u_j$ universal to $C$** and **$C$ a clique** (else $B_{3,2}$ on $\{v_1, r_1, r_2, u_j, w_1, w_2\}$).
   - **Radius-2 Domination of Saturated $P_5$ (3-line pure human proof):** In any graph with $\mathrm{tree}(G) \le 5$, no vertex lies at distance $\ge 3$ from any induced $P_5$ (even if the entry vertex $s$ sees all of $P_5$, $\{z, w, s, x_1, x_3, x_5\}$ is an induced $6$-tree). Hence $\mathrm{dist}(v_\ell, R_1) \in \{1, 2\}$, and when $\mathrm{dist}(v_\ell, R_1) = 2$ via $v_\ell - s_1 - R_1$, minimality + Theorem K3-L2 + Strong K3-L4 leave **only two possibilities**: $N_{R_1}(s_1) = \{r_1, r_2\}$ or $N_{R_1}(s_1) = \{r_2, u_j\}$.
   - **Collapse of $p = 2$:** Across all $6$ orderings of $(r_1, r_2, u_j)$, the **entire $\mathrm{dist}(v_\ell, R_1) = 1$ case** (both $j < t$ and $j = t$) is **completely killed ($0$ survivors)**, forcing **$\mathrm{dist}(v_\ell, R_1) = 2$**; **both boundary cases** ($r_2 = v_\ell$ and $r_2 \in C' \ne C$) are **100% killed ($0$ survivors across all subcases)**; the **entire `dist2_via_core` case** is **completely killed ($0$ survivors)**; **4 of 6 orderings in `dist2_external`** (`r2 < uj < r1`, `uj < r2 < r1`, `r2 < r1 < uj`, `uj < r1 < r2`) are **completely killed ($0$ survivors)**; and the final two orderings (`r1 < uj < r2`: $2$ graphs; `r1 < r2 < uj`: $7$ graphs) collapse to **only $9$ total graphs across the entire $p = 2$ universe**, **all $9/9$** having BOTH `{r_1}` (separating `{v_1, r_1^-}`) and `{s_1}` (separating `{v_\ell}`) as $1$-cuts before applying $3$-connectivity.
