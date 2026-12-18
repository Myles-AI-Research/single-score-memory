#set document(title: "Sharp Capacity of Single-Score Memory with Noisy Queries",date: none)
#set page(paper:"us-letter",margin:(x:66pt,top:66pt,bottom:62pt))
#set text(font:"Libertinus Serif",size:11.8pt,lang:"en",fill:rgb("1b2635"))
#set par(justify:true,leading:0.65em,spacing:1em)
#let ink=rgb("14586b")
#let lab(x)=text(font:"Libertinus Sans",weight:"bold",fill:ink,x)
#show heading.where(level:1): h => block(above:14pt,below:12pt)[#text(size:16.2pt,lab(h.body))]
#show heading.where(level:2): h => block(above:13pt,below:7pt)[#text(size:12.3pt,lab(h.body))]
#show link: set text(fill:ink)
#show math.equation.where(block:true): set block(above:9pt,below:9pt)
#set table(stroke:none,inset:(x:5pt,y:4pt),fill:(i,j)=>if j==0 {rgb("dcebf0")} else if calc.odd(j){rgb("f3f6f8")})
#let tag(x)=text(weight:"bold",fill:ink)[#x#h(0.28em)]
#let ref(id,x)=link("https://arxiv.org/abs/"+id,x)
#text(size:23.5pt,weight:"bold")[Sharp Capacity of Single-Score Memory\ with Noisy Queries]
#v(6pt)
#tag[Abstract.] Consider a memory that sums signed feature vectors and answers a query by thresholding one inner product. It must recognize missing entries and tolerate a bounded error on every read. The addresses are independent random sign strings of length $2d$. Each has one alternative query of bit correlation $rho$. The two feature maps can differ and must be fixed before sampling. We require simultaneous correctness for every sparse signed table, equivalently for every legal history with stable write addresses and thresholded replacement.

For $d^2$ possible entries and error radius $eta$ with $rho^3 ≤ 2 eta < rho^2$, the sharp leading load is
$ (rho^2 - 2 eta) d / (ln d) . $
Here and throughout, logarithms are natural unless marked otherwise. The converse is independent of feature dimension. In $d^2$ coordinates a negative constant offset realized by distinct read and write features doubles the best leading constant for identical features. The proof couples a bound on sums of the largest interferences to a polynomial extremal problem. We obtain a degree hierarchy for polynomial catalogues, a larger constructive load below the cubic boundary, and a separate obstruction to alternating write addresses. The low-error rate is sharp under a one-sided degree bound. A compressed archive with multiple comparisons has a different capacity. Controlled language experiments show why the quality of the address itself matters.

= 1. What can widening a memory buy?
Suppose two scarves are on file and their locations can change. A later question can use a different description. A third scarf may never have been entered. One way to store the records is to add a vector for each item in the east room and subtract one for each item in the west room. A near-zero response means there is no record. Even if each unwanted response is small, their signs can align. All the other items can then impersonate the missing scarf.

The difficulty comes from a conflict in the choice of features. Products of more input bits reduce typical interference, but the expected agreement of a product of $j$ distinct signs falls to $rho^j$. The upper bound must account for every nonlinear feature map, including maps with cancellations across degrees. We use weakly correlated tests to discover how much agreement the map must retain on the most troublesome unrelated addresses.

The guarantee is deliberately strong. It protects all label choices after the catalogue is drawn. It says little about a typical conversation. It concerns one specific read and update interface. A key archive, a recurrent network with a different update, and a decoder allowed to inspect the entire state can behave differently.

#pagebreak()
= 2. Model and sharp statements

Let $m=2d$, $cal(X)={-1,1}^m$, and $0<rho<1$. Draw $n$ independent pairs $(X_i,Y_i)$. Each $X_i$ is uniform. Independently flip its bits with probability $(1-rho)/2$ to form $Y_i$. This single draw supplies both query forms throughout the history. The index $i$ specifies the experiment. The device sees only a string. It receives no catalogue, identity, previous value or insertion flag.

Choose maps $a,b:cal(X) arrow.r RR^D$ with Euclidean norms at most one, and threshold $theta$, before sampling. Write $K(x,y)=⟨a(x),b(y)⟩$, $lambda=2 eta$, $eta≥0$. From state $M$, a query $u$ receives $⟨M,b(u)⟩+e$ with $|e|≤eta$. The responses above $theta$, below $-theta$ and in between are $+1,-1,0$. A tie is failure. For a write at $X_i$ with new value $v in {-1,0,1}$ the device first reads at $X_i$, obtaining $hat(v)$, then sets
$ M arrow.l M + (v-hat(v))a(X_i). $
Arithmetic on the state is exact. The intended table starts empty, as does the memory. A legal sequence has at most $s$ nonzeros at every prefix. Success means correctness of every read including internal ones, for every legal finite history, query form and error sequence. Reliability means success probability tending to one. Pre-sample random coins can be fixed by averaging. Maps can change with $d$.

#tag[Theorem 1 (capacity).] Fix an integer $k≥1$ and $rho^(k+1) ≤ lambda < rho^k$. Let $n=floor(d^alpha)$ with $alpha>k/2$ and put
$ z=sqrt(((alpha-k/2) ln d)/d), quad C_k=2^(k-2)(rho^k-lambda). $
Every reliable sequence has $limsup s z^k ≤ C_k$, for arbitrary $D$. Every fixed positive constant below $C_k$ is attainable as a limit of $s z^k$ for $D≥d^k$ if $k≥2$, or $D≥2d$ if $k=1$. For identical maps the sharp constant is $(rho^k-lambda)/2$.

#tag[Corollary.] For $n=D=d^2$ the two sharp regimes are
#align(center)[
#table(columns:(auto,auto,auto),align:center,
[Error range],[Load scale],[Optimal multiplier],
[$rho^2≤lambda<rho$],[$sqrt(d/(1.5 ln d))$],[$(rho-lambda)/2$],
[$rho^3≤lambda<rho^2$],[$d/(ln d)$],[$rho^2-lambda$])]
When $lambda≥rho$, even one live entry is impossible with high-probability guarantees in this scaling. For $0<lambda<rho^3$ we prove $Omega(d/sqrt(ln d))$ and $O(d)$, leaving a gap for unrestricted maps. It is optimal under a fixed degree cap $b≥3$ on either feature map. If $lambda=0$ the rank argument below loses its positive separation parameter. No optimal zero-error rate is claimed.

At each lower endpoint in the table the tempting higher degree spends all its expected signal on the two error allowances. An additional argument is needed to rule out schemes that keep a vanishing fraction of lower degrees.

#pagebreak()
= 3. Removing time and controlling signed interference

For each $i$ and $u in {X_i,Y_i}$ let $A_h (i,u)$ denote the sum of the $h$ largest absolute values $|K(X_j,u)|$ for $j≠i$, padding with zeros. Set $A_0=0$ and suppose $1≤s≤n$.

#tag[Proposition 2.] Success on a fixed catalogue is equivalent to
$ A_s (i,u)+eta < theta, quad theta+eta+A_(s-1)(i,u) < K(X_i,u) $ 
for every such row. In particular $eta<theta<1-eta$.

#tag[Proof.] With all old values correct, induction gives $M=sum_j v_j a(X_j)$ for the current table $v$. In this state the largest possible absolute interference on a missing item equals $A_s$. Choose the support of the largest entries and set each sign to agree with its score. For a live positive item use the opposite signs on at most $s-1$ other entries, and take error $-eta$. Negating handles a live negative item. Every table is reachable by inserting its nonzero entries once. Thus failure of either inequality precludes a guarantee over all histories. Conversely the inequalities keep every read strictly correct, so the induction applies at each subsequent write. $square$

The upper bounds already hold for static retrieval from signed sums. They still apply if write-time thresholds are tuned separately, since successful self-reads preserve those sums. Even giving the query row its own threshold cannot defeat the central estimate. Indeed
$ A_(s-1)(i,u) < (K(X_i,u)-lambda)/2. $
One common threshold suffices for the constructions. For instance, with $eta=0.1$, $theta=0.4$, diagonal $0.8$ and two foreign scores $0.17$ and $-0.16$, every single foreign score passes the blank test. Taking the two labels as $+1,-1$ yields $0.33$, which crosses the threshold with positive error. The upper bounds use only the alternative queries, except where explicitly stated.

== The spectrum at different correlations
Let $P(r)=bb(E)_r K(X,Y)$ for a fresh uniform pair of strings with independent bit correlation $r$. Under the independent law the density of this pair is
$ L_r (x,y)=product_(i=1)^m (1+r x_i y_i). $
For $S subset.eq {1,...,m}$ put $chi_S (x)=product_(i in S) x_i$ and $hat(a)_S=bb(E) a(X)chi_S (X)$. Expanding the product yields
$ P(r)=sum_(j=0)^m c_j r^j, quad c_j=sum_(|S|=j) ⟨hat(a)_S,hat(b)_S⟩, quad sum_j |c_j|≤1. $
The budget follows from Cauchy-Schwarz and Parseval, since the characters form an orthonormal basis and the two mean squared norms are at most one. The $c_j$ can be signed. For $a=b$ they are nonnegative. More generally, under any law $Y=X dot Z$ (coordinatewise multiplication), with an exchangeable sign vector $Z$ independent of $X$, replace $r^j$ by $bb(E) product_(i=1)^j Z_i$. This follows by orthogonality in $X$.

#pagebreak()
= 4. A finite converse with explicit constants

Here is a shorter proof of the order bound in the open quadratic regime. It gives a finite inequality and is the part most extensively checked in Lean. The sharper proof in Sections 5 to 8 does not rely on the loss in this estimate.

#tag[Proposition 3.] Suppose the failure probability is at most $delta≤1/2$. Split the indices into disjoint groups of sizes $R,C>0$. For any $0≤t≤rho$ and $H>0$,
$ t^2 (lambda-2delta-rho^3) ≤ 2rho^2 B + rho^2 t^3, $
$ B=1/s + H (4 R+2(R+C-1))/(R C) + (1+3t^2)^m/H^2. $

#tag[Proof.] For a row in the first group and a column in the second let
$ U=|K(X_j,Y_i)| bold(1)_(|K(X_j,Y_i)|>1/s), quad mu=bb(E)_0 U. $
On success, fewer than $s$ terms per row exceed the cutoff, and their sum is at most one, by Proposition 2. Write $Z$ for the rectangular sum. Its mean is $M=R C mu$. Two entries sharing neither index are independent. Each other pair has product expectation at most $mu$, since both lie in $[0,1]$. Thus
$ bb(E)Z^2 ≤ M^2+(R+C-1) M. $
Pointwise $2M Z ≤ 2M R+ Z^2 + M^2 bold(1)_"failure"$, using the square of $Z-M$ on failure. Take expectations and divide if $M>0$ to obtain $M≤4R+2(R+C-1)$. No independence after conditioning on success was used.

For $ell=L_r≥0$ we have
$ |K|ell ≤ ell/s+H U+ell^3/H^2. $
Split according as the score is light, the density is at most $H$, or the density is larger. Under the independent law the third moment is $(1+3r^2)^m$ by multiplication. Hence $|P(r)|≤B$ at $r=0,t,-t$. The degree-two truncation $p$ differs from $P(r)$ by at most $|r|^3$. For $t>0$, quadratic interpolation gives
$ t^2 p(rho) = rho(rho+t)p(t)/2 + rho(rho-t)p(-t)/2 - (rho^2-t^2)p(0). $
Finally $P(rho)≥lambda-2delta$ by the singleton test and $|K|≤1$. Substitution proves the bound. The case $t=0$ is immediate. $square$

For balanced groups and $n=d^2$, take $H=d^(4/5)$ and $t^2=(ln d)/(20d)$. Both extra terms in $B$ are $o(t^2)$, since the numerator of the last term is at most $d^(3/10)$. This proves $s=O(d/(ln d))$ for $lambda>rho^3$. A third-moment estimate alone in this form loses the leading constant.
#pagebreak()
= 5. From a catalogue to bounded changes of law

We now prove the sharp converse. All little-oh bounds in Sections 5 to 8 refer to a reliable sequence. Pass to a subsequence on which $s z^k$ is bounded below by a positive constant, possibly tending to infinity. Put $h=s-1$. A row is the matched pair $W=(X,Y)$, and a foreign column $V$ is uniform and independent. Write
$ F(W,V)=|K(V,Y)|, quad T(W) = max(0,(K(X,Y)-lambda)/2), quad M=bb(E)T. $
On success the sum of any at most $h$ entries in a row of foreign columns is at most $T$. Also, failure of the singleton separation has probability $o(1/n)$ for one matched pair, since the $n$ tests are independent and all pass with probability tending to one. In particular
$ P(rho) ≥ lambda + 2 M - o(1/n). $

#tag[Lemma 4.] There is a single function $g:cal(X) arrow.r [0,1]$, with $bb(E)(1-g)=o(1/n)$, such that for $K'(v,y)=g(v)g(y)K(v,y)$ and every nonnegative density $D_0 (V,Y)≤H$ with $bb(E)_V D_0 (V,y)=1$,
$ |bb(E) D_0 K'| ≤ M/h + O(H M/n + H/n^2). $

#tag[Proof.] Split the catalogue into $R=floor(n/2)$ independent rows and $C=n-R$ independent columns. Call a row bad if with $C$ fresh columns its sum constraint fails with probability greater than $1/2$. If any bad row occurs, select the first using the rows alone. The independent columns then cause failure with probability at least $1/2$. Hence the probability that any occurs is $o(1)$ and the population mass of such rows is $o(1/n)$.

For each other row truncate to $U=F bold(1)_(T/h<F≤T)$. If $T>0$, the independent sum of $C$ copies of $U/T$ is at most one with probability at least $1/2$. The argument of Proposition 3 with one dependent entry per variable gives mean at most six for this sum. Thus $bb(E)_V U≤6T/C$, also true at $T=0$.

An edge $F>T$ is forbidden anywhere in the sampled rectangle. Remove rows with edge probability greater than $1/n$ and likewise columns. Each removed set has mass $o(1/n)$ by the same first-occurrence argument, since at least $floor(n/2)$ independent trials give a fixed positive chance of hitting such an edge. The remaining edge indicator has mean $p$ and all conditional degrees at most $1/n$. The count $Z$ in a fresh rectangle has mean $a=R C p$ and second moment at most $a^2+a+(R+C-2)a/n$. Indeed distinct incident edges have joint probability at most $p/n$. Hence $Pr(Z>0)≥a^2/(bb(E)Z^2)$ when $a>0$. This probability tends to zero, so $p=o(n^(-2))$.
#pagebreak()
= 6. Tests near the interference scale

#tag[End of Lemma 4.] Let $G$ denote the surviving rows after both row exclusions, and $J$ the surviving columns. Set $g(y)=bold(1)_J (y) Pr(G mid Y=y)$. Since $V$ is independent of $W$, integrating out the matched $X$ gives
$ bb(E) D_0 |K'| ≤ bb(E) D_0 bold(1)_G (W) bold(1)_J (V) F(W,V). $
Below the cutoff $T/h$ the right side contributes at most $M/h$ by conditional normalization. The middle part contributes at most $6H M/C$, and the remaining edges at most $H p$. This proves the lemma. $square$

Both marginals remain uniform under the ordinary bit-noise law. Thus $|P'(r)-P(r)|=o(1/n)$ uniformly, where $P'$ denotes the correlation polynomial of the masked maps. They still have the same norm bounds, and identical maps remain identical. Below $c_j$ denotes the coefficients of $P'$.

#tag[Lemma 5.] For any fixed $x in (-1,1)$ there are conditional densities as in Lemma 4 with $H≤d^(alpha-k/2-epsilon)$ for some $epsilon>0$. Their multipliers $w_j$ on degree $j$ satisfy
$ w_0=1, quad w_j=z^j (x^j+o(1)) quad (1≤j≤k+1), quad
sup_(j≥k+2) |w_j|=O(z^(k+2)). $
The test for $-x$ can use multipliers $(-1)^j w_j$.

#tag[Proof.] Choose $|x|<q<1$. Take $V=Y dot Z$, where $Z$ is drawn from independent signs of mean $u=x z/q$ conditioned on their empirical mean $v$ satisfying $|v-u|≤2/sqrt(m)$. Then independently flip each sign of $Z$ with probability $(1-q)/2$ before forming $V$. The conditioning event has probability at least $3/4$ by Chebyshev's inequality. On it, the log density before conditioning relative to fair signs is
$ m/2 ((1+v) ln(1+u) + (1-v) ln(1-u)) =
m u^2/2 + o(ln d). $
This follows by Taylor expansion, with error $O(m u^4+sqrt(m)|u|)$. Conditioning costs a bounded factor. The final flips preserve uniform measure and cannot increase the maximum density. Since $m u^2/2=(x/q)^2 (alpha-k/2) ln d$, the required slack follows.

At a fixed empirical mean $v$, let $b_j$ be the moment of the product of $j$ distinct signs before the flips. Multiplying the product by the sum of all $m$ signs and separating repeated indices gives
$ b_0=1, quad b_1=v, quad (m-j)b_(j+1)=m v b_j - j b_(j-1). $
#pagebreak()
= 7. Extracting the sharp constant

For fixed $j$, the recurrence gives $b_j/z^j=(x/q)^j+o(1)$ uniformly on the band since $m z^2 arrow.r infinity$. Up to $j≤A ln d$ it gives $|b_j|≤(B z)^j$ for a sufficiently large constant $B$ depending on $A,q,alpha,k$. Indeed the two induction ratios are bounded by $(2 abs(v))/(B z)$ and $2j/(m B^2 z^2)$, whose sum can be made at most one. Beyond this range choose $A$ so large that $q^(A ln d)≤z^(k+2)$. Averaging and multiplying by $q^j$ proves Lemma 5. Reflection gives the last assertion. $square$

Apply these tests at any fixed finite set of interior points. Lemma 4 and $alpha>k/2$ give
$ |sum_j c_j w_j| ≤ M/h+o(M z^k)+o(z^(k+1)). $ 
Indeed $H/n^2≤d^(-alpha-k/2-epsilon)=o(z^(k+1))$. Using $k+1$ distinct points and the budget on the tail from degree $k+1$ onward, solve for $c_j z^j$ for $0≤j≤k$. The coefficient matrix after rescaling converges to an invertible Vandermonde matrix. Hence
$ c_j=O((M+z) z^(k-j)) quad (0≤j≤k). $

== Why the endpoint cannot use the next degree
We claim $M+|c_k|=Omega(z)$, even if $lambda=rho^(k+1)$. Under correlation $r=rho-b z$, with $b>0$ small and fixed, the probability of singleton failure is $o(z)$. To see this, let $L$ be the likelihood ratio against correlation $rho$. For a fixed integer $p>1$ each bit contributes a factor of mean one, within $O(b z)$ of one. Here the tilt is applied on the original sample space, before masking. The binomial expansion gives $bb(E)_rho L^p≤exp(O_p (m b^2 z^2))$. Hölder bounds the changed failure probability by
$ (o(1/n))^(1-1/p) d^(O_p (b^2)). $
Choose $p$ large and then $b$ small since $alpha>1/2$. Thus $P'(r)≥lambda-o(z)$. If $M+|c_k|=o(z)$ along a subsequence, the low coefficients sum to $o(z)$, giving $P'(r)≤r^(k+1)+o(z)$, a contradiction by the first-order decrease. This proves the claim.

For $n=d^2$, $lambda≥rho$, the same tilt already rules out load one with a fixed threshold. Write $w=theta-eta$. A disjoint matching of foreign pairs implies $P(0)≤w+o(1/n)$. Meanwhile $P(r)≥lambda+w-o(z)$ by tilting the stronger live singleton test. The budget gives $P(r)≤P(0)+r$, a contradiction. Here one may take $z=sqrt((ln d)/d)$.
#pagebreak()
= 8. The extremal polynomial and a matching memory

Return to $rho^(k+1)≤lambda<rho^k$. Average the tests at $x$ and $-x$ with relative sign $(-1)^k$ to cancel the degree $k+1$ term. After division by $z^k$, the polynomial
$ f_d (x)=sum_(0≤j≤k, j equiv k " mod " 2) c_j z^(j-k) x^j $
satisfies at any fixed interior point
$ |f_d (x)|≤M/(h z^k)+o(M+|c_k|). $
Here the tail is $O(z^2)$ and the multiplier errors are $o(M+z)$ by Section 7. Put $A=h z^k$. For any fixed $0<a<1$, use the $k+1$ points $a cos(i pi/k)$, $0≤i≤k$. The leading coefficient is bounded by $2^(k-1)a^(-k)$ times the maximum absolute value on these points. Indeed $T_k (cos u)=cos(k u)$ has leading coefficient $2^(k-1)$ by the cosine recurrence. If the bound failed, subtract a multiple of $T_k (x/a)$ cancelling the leading term. The difference would alternate signs and have $k$ roots despite degree at most $k-1$. Hence
$ |c_k| ≤ (2^(k-1)/a^k) M/A+o(M+|c_k|). $
For identical maps, all coefficients are nonnegative, so evaluating at $a$ suffices and the factor $2^(k-1)$ disappears. Since $A$ is bounded away from zero, $|c_k|=O(M)$ and $M=Omega(z)$. All lower coefficients are $o(M)$. Consequently
$ lambda+2M ≤ P'(rho)+o(M)
≤ |c_k|rho^k + (1-|c_k|)rho^(k+1)+o(M)
≤ lambda+|c_k|(rho^k-lambda)+o(M). $
Combine these bounds, divide by $M$, and let $a$ increase to one. This proves the converse, including the case of unbounded $A$ by contradiction.

== Construction
Fix $s z^k arrow.r A_0$ below the claimed constant, $A_0>0$. Set $l=(1+epsilon)z$ for small fixed $epsilon>0$. Let $Q(v)=2^(1-k) l^k T_k (v/l)$, or $Q(v)=v^k$ for identical maps. It is monic and its coefficient absolute sum $B$ is $1+O(z^2)$. We implement $Q(v)/B$ at normalized overlap $v=x^T y/m$.

For $k≥2$, independently draw $d^k$ features. Select degree $j$ with probability proportional to the absolute coefficient, and draw $j$ uniform coordinates with replacement. Use their product on both sides, changing the read sign for negative coefficients. Scale each vector by $1/sqrt(d^k)$. The empty product is one. For $k=1$ use the normalized input itself.
#pagebreak()
= 9. Simultaneous control and the low-error range

Each sampled score has the desired mean conditional on its pair of strings. By Hoeffding's inequality and a union bound over $2n^2$ pairs, all differ from their means by $O(sqrt((ln d)/d^k))=o(z^k)$ with probability tending to one for $k≥2$. The $k=1$ implementation is exact. Averaging the joint failure probability over feature choices gives fixed maps with the same asymptotic guarantee. Matched overlaps converge uniformly to $rho$ for alternatives, and equal one for originals. Thus every diagonal is at least $rho^k-o(1)$.

A union bound gives $|v|≤C z$ for all foreign overlaps for some constant $C$. Using this maximum alone would lose the sharp constant. In any fixed row, conditional on its query, the foreign columns are independent and
$ Pr(|v|>l) ≤ 2exp(-d l^2). $
The expected number outside the interval is at most $2 d^(alpha-(1+epsilon)^2 (alpha-k/2))=o(s)$ by a polynomial factor. For any fixed $delta>0$ the chance of at least $r=ceil(delta s)$ such columns is at most $(e n Pr(|v|>l)/r)^r$ by choosing the offending subset. This survives a union bound over $2n$ rows. Thus a uniformly vanishing fraction of the top $s$ entries can exceed the band, in probability. Each exceptional term is $O(z^k)$ by the bound $C z$. The others are at most $2^(1-k) l^k+o(z^k)$, or $l^k+o(z^k)$ for identical maps. Taking $theta=rho^k/2$ and $epsilon$ sufficiently small gives both strict inequalities in Proposition 2. This proves Theorem 1. $square$

#tag[Smaller catalogues.] If $0<alpha≤k/2$, the order is $Theta(n)$ with the same dimension assumptions and $lambda<rho^k$. Split the bits into $k$ disjoint blocks of length $floor(2d/k)$ and tensor their normalized vectors. The dimension fits. The squared foreign score has mean $O(d^(-k))$ and fourth moment (of the score) $O(d^(-2k))$, by independence and the fourth moment of a sign sum. The maximum bound alone suffices for $alpha<k/2$ since $n((ln d)/d)^(k/2)=o(1)$, giving full load. At equality, the sum of squared scores in every row is $O(n d^(-k))$ with high probability. Indeed the eighth moment of a score is $O(d^(-4k))$ by counting even multiplicities. Expanding the fourth centered moment of the sum gives $O(n^2 d^(-4k))$ by conditional independence, hence row failure $O(1/n^2)$. Cauchy-Schwarz bounds $A_s$ by $O(sqrt(s n/d^k))$. Take a sufficiently small constant fraction of $n$. Matched block overlaps concentrate as before.

#tag[Low error at width $d^2$.] For $n=d^2$ and $lambda<rho^3$, sample $d^2$ products of three bits with replacement. The mean foreign score is $v^3$, uniformly $O(((ln d)/d)^(3/2))$. Sampling adds $O(sqrt(ln d)/d)$ uniformly. Diagonals exceed $rho^3-o(1)$ with high probability. Proposition 2 with $theta=rho^3/2$ gives the claimed lower bound.
#pagebreak()
= 10. A rank bound and the cost of moving writes

Equip functions on the cube with uniform probability measure. Any kernel $J$ of rank at most $D$ satisfies
$ |bb(E)J(X,X)|^2 ≤ D bb(E)_0 J(X,V)^2. $
Indeed, divide its matrix by $2^m$. The left side is the squared trace, bounded by rank times the squared Frobenius norm by projecting onto its range and applying Cauchy-Schwarz. Here $V$ is uniform and independent.

#tag[Proposition 6.] For $n=D=d^2$ and fixed $eta>0$, reliability implies $s=O(d)$.

#tag[Proof.] A singleton requires $K(X_i,X_i)>lambda$ so the diagonal mean is at least $lambda-o(1)$. Use the heavy variable from Section 4 with $Y_i$ replaced by $X_i$. Its mean is $O(1/n)$. For each fixed $epsilon>0$, on success there are at most $1/epsilon$ entries greater than $epsilon$ in absolute value per row, provided $s>1/epsilon$. We need a little-oh estimate at this scale.

For an arbitrary fixed row, the chance that a binomial count with $C$ trials exceeds this fixed bound tends to zero on average over rows. Thus $C p_y$ tends to zero in probability, where $p_y=Pr_V (|K(V,y)|>epsilon)$, since any fixed positive lower bound on $C p_y$ gives a positive lower bound on that tail. Moreover rows where this tail exceeds $1/2$ have mass $o(1/n)$ by the first-occurrence argument of Lemma 4. On all other rows $C p_y$ is uniformly bounded by the second-moment argument of Section 4 with a fixed count cap. Hence $bb(E)p_y=o(1/n)$. Splitting the second moment at $1/s$ and $epsilon$ yields $bb(E)_0 K^2≤1/s^2+O(epsilon/n)+o(1/n)$. Send $epsilon$ to zero and apply the trace bound. Bounded loads are harmless. $square$

#tag[Theorem 7.] Allow either address on writes, subtracting at the supplied address. Even at load one, guaranteeing $T$ insert-delete cycles requires $T=O(d)$ when $n=D=d^2$ and $eta>0$.

#tag[Proof.] Repeating insertion of $+1$ at $X$ and deletion at its mate $Y$ leaves the projected residual $T(K(X,V)-K(Y,V))$ on a foreign query $V$. Earlier errors are already failures. The empty score has magnitude below $theta-eta≤1$. Thus the absolute difference is at most $1/T$ except with probability $o(1/n)$ by testing disjoint pairs. For each $V$ the noise expansion of the scalar function $K(dot,V)$ bounds half the mean squared difference below by $(1-rho)$ times its variance over $X$. Center $K$ in the first argument. Its rank is at most $D$ since centering multiplies the matrix on the left by a projection. It has squared norm $O(1/T^2)+o(1/n)$, and diagonal mean at least $lambda-o(1)$ by the live and foreign singleton tests with the common threshold. Apply the trace bound. $square$

#tag[Shorter horizons.] Put $w=theta-eta$. The same cycle read at $X$ gives $Delta=P(1)-P(rho)≤w/T+o(1/n)$, by transposing the matched pair in the expectation. Since $P(0)≤w+o(1/n)$, identical maps give $Delta≥(1-rho)(P(1)-P(0))≥(1-rho)lambda-o(1)$ and hence $T=O(1)$.

For distinct maps, set $z=sqrt((ln d)/d)$ and $r=rho-b z$ as in Section 7. For $v=r/(2-rho)$ and every $j≥1$, $|r^j-v(1-rho^j)|≤v$, since $r^j+v rho^j≤r+v rho=2v$. Thus $lambda-o(z)≤P(r)-P(0)≤v+v Delta$. This gives $T=O(1)$ if $lambda>rho/(2-rho)$, and $T=O(1/z)$ at equality.
#pagebreak()
= 11. The low-error rate for polynomial features

The remaining logarithm in Proposition 6 can be recovered under a one-sided restriction. Degree means multilinear degree on the sign cube, after reducing repeated variables. The coefficients can be arbitrary and the two maps need not agree.

#tag[Theorem 8.] For $n=D=d^2$ and fixed $eta>0$, if every coordinate of either the write map or the read map has degree at most $b≥1$, reliability implies
$ s=O(d min(1,sqrt(b/(ln d)))). $
In particular, for fixed $b≥3$ and $0<lambda<rho^3$, the optimum in this class is $Theta(d/sqrt(ln d))$ by the triple construction.

#tag[Proof.] Use independent uniform original strings $X,V$. The rectangular estimate from Section 4 with original query rows gives
$ Pr(|K(X,V)|>1/s) ≤ O(s/n)=O(1/d), $
by Proposition 6. Suppose the polynomial side is $X$, interchanging arguments otherwise. Drop the $V$ columns where this conditional probability exceeds $d^(-1/2)$. Their mass is $O(d^(-1/2))$. Zeroing those columns gives a kernel $J$ of rank at most $D$, polynomial in $X$ at each fixed $V$.

For $b≤(ln d)/(8 ln 9)$ take $p$ the largest even integer at most $(ln d)/(4b ln 9)$. Thus $p$ is comparable to $(ln d)/b$. For larger $b$ the claim already follows from Proposition 6. For fixed $V$, apply the #ref("1206.0717")[Bonami-Beckner inequality, Theorem 1 in the linked account], to $f=J(dot,V)^p$ of degree at most $b p$. It gives
$ bb(E) f^4 ≤ 9^(b p) (bb(E) f^2)^2. $
Cauchy-Schwarz bounds the contribution to $bb(E)f^2$ from $|J|>1/s$ by $(9^(b p) d^(-1/2))^(1/2) bb(E)f^2$, at most half of $bb(E)f^2$ for large $d$. Hence $bb(E)_0 J^(2p)≤2s^(-2p)$.

On the other hand the matrix with entries $J(x,v)^p$ has rank at most $binom(D+p-1,p)$ by the multinomial formula. This is the symmetric-power argument behind the #ref("0909.0206")[Welch bounds of the type discussed by Datta, Howard and Cochran]. Its diagonal mean is at least $(1-o(1))lambda^p$ by the original singleton test and even parity. Section 10 gives
$ (1-o(1))lambda^(2p) ≤ 2 ((e(D+p-1))/p)^p s^(-2p). $
Taking roots proves the assertion. $square$

The proof needs polynomial dependence on only one side because the exceptional set is removed on the opposite side. High-degree spikes can defeat the fourth-moment step. A fixed norm budget by itself does not justify that step.
#pagebreak()
= 12. What multiple comparisons can do

#tag[Proposition 9.] Suppose $rho>lambda$. For a target failure probability $delta$ and similarity rounding error at most $tau≥0$ with $g=rho/2-eta-tau>0$, take
$ L=ceil((2/g^2) ln(4 n^2/delta)) ≤ 2d. $
Save only the first $L$ signs of one supplied address per active item, one label bit and an occupancy bit. On a query compare normalized prefix inner products with every occupied slot, adding an arbitrary error of magnitude at most $eta$ to each rounded score. Accept the unique match above $rho/2$, returning zero if there is none. On a write use the same rule to locate the entry. Replace the address and value, clear on deletion, or insert in a vacant slot as appropriate. Deleting an absent item does nothing.

#tag[Proof.] A matched alternative has mean overlap $rho$, an identical key has overlap one and every unrelated pair has mean zero. The one-sided tail at distance $g$ is at most $exp(-L g^2/2)$ by Hoeffding. There are at most $4n^2$ ordered comparisons, including both forms on both sides. Outside their union of bad events every decision is strict, including with both errors. Scan to remember a vacant position and the matching position. An induction proves correctness at every prefix, even if writes use either of the two forms. $square$

With $n=d^2$, $delta=1/n$ and fixed positive gap this gives $Omega(d^2/(ln d))$ live entries in $O(d^2)$ bits. The bound is asymptotic. If $L>2d$, it gives no certificate. A serial scan costs $O(s L)$ bit comparisons and additions of unit increments, with $O(L+ln s)$ extra bits including the key buffer. Binary popcounts by a tree use linear gate count per slot and logarithmic depth. Parallel matching and vacancy selection can be reduced in logarithmic depth in $s L$ with linear workspace and bounded fan-in. Exact integer comparison avoids rounding by choosing a rational threshold inside the slack.

#tag[Space check.] Even arbitrary deterministic causal devices with $B$ persistent bits, no advance catalogue and state-preserving queries require $B≥(1-o(1))s log_2 n$ for $s=o(n)$ in this model. Insert the first $s$ positive records with zero noise. Given the resulting state, let $p$ be the uniform mass of strings read as positive. Independent uninserted original keys must all avoid this set. Since $(1-p)^(n-s)≤exp(-(n-s)p)$, reliability implies $p≤1/n$ with probability tending to one. All inserted keys must belong to the set. The probability that any one of the at most $2^B$ such small sets contains them all is at most $2^B n^(-s)$. This proves the bound. For arbitrary loads repeat the argument with $min(s,floor(n/2))$. This is the usual approximate-membership counting argument.
#pagebreak()
= 13. Conditions that change the conclusions

#tag[Where the gain comes from.] At $k=2$ the monic polynomial in Section 8 is $v^2-l^2/2$. It centers the whole interval of weak accidental overlaps. The negative constant can be implemented by one coordinate of opposite signs, or by the sampled mixture. With identical maps the mean score at independence is nonnegative. The small-overlap band then forces the full quadratic height. The factor of two is a leading-constant statement at growing $d$. Adding an arbitrary offset to a small example need not help.

#tag[A direct countertest.] Drop the norm bound but keep the same raw error. Scale both sides of a cubic construction by a fixed large constant and scale the threshold accordingly. The effective error can be made smaller than $rho^3/2$, breaking the quadratic bound. Conversely, if feature choice is postponed until the full list of matched addresses is known, with high probability all strings are distinct. Mapping the two forms to the same basis vector then stores every item at $D=n$ for $lambda<1$. This last construction encodes the whole matching externally. If all possible flips in place of one sampled mate were required, two objects could share a query and already conflict at load one.

#tag[Which noise accumulates?] Stable writes with integer signs can be implemented exactly by storing unscaled integer sums. Each coordinate lies between $-s$ and $s$ after a correct write. The old term can be removed first. A dot product uses an integer accumulator up to $D s$ in magnitude, followed by rescaling. The per-read error budget must include any rounding. With arbitrary additive errors on the state even repeated no-op writes could accumulate an unbounded error along one read vector. Our theorem assumes no such perturbation.

#tag[Finite arithmetic and resources.] The sampled implementation uses $D ceil(log_2 (2s+1))$ persistent bits plus feature wiring of at most $D(k ceil(log_2 m)+ceil(log_2 (k+1))+1)$ bits, one shared choice of degree and coefficient sign per cell. Generating signs and taking one score or updating costs $O(k D)$ elementary word operations. A streaming implementation needs the current address, two pass counters and an accumulator. The parallel dot product has logarithmic reduction depth. At equal persistent bits, a slot budget of $B$ permits $floor(B/(L+2))$ entries up to $n$, with extra work charged as in Section 12. The dimension-free converse does not give free real arithmetic to the archive.

#tag[Average versus uniform.] Holding a row and support fixed but drawing independent fair labels gives interference with variance equal to the sum of squared entries. The worst aligned magnitude is the sum of absolute entries. For $h$ equal magnitudes these scales differ by $sqrt(h)$ in root mean square. The converse cannot be used to predict average model accuracy.
#pagebreak()
= 14. Checks on finite examples

We built two independent tests of Proposition 2. An integer simulation starts empty, visits every sparse signed support in all insertion orders until failure, and probes both cues at both error endpoints. On surviving prefixes it also tries every legal replacement and deletion at each endpoint and then reads all entries. A second calculation sorts the original cross scores and applies the two inequalities. Endpoints suffice because each correct decision region is an interval. Exhaustive testing here covers finite table configurations and local extensions. The history induction supplies the infinite-horizon step.

The two checks agreed on 240 four-item configurations, of which 44 passed. The simulation visited 3,376 insertion runs and made 4,964,851 explicit test reads, excluding internal replacement reads. A separate exact sum over four-bit strings checked a signed spectrum with coefficients
$ (-17/512, 3/256, -1/32, 5/256, 17/512) $
at six correlations, including negative values and both endpoints.

#tag[Drift witness.] In units of one fifth, take writes $(4,0,1)$ and $(0,4,-1)$ and alternative queries $(4,0,-1)$ and $(0,4,1)$. The reader uses the supplied three-vector itself, as does the writer. Set $theta=8/25$, $eta=2/25$. The original and alternative diagonal scores are $17/25$ and $15/25$, and the absolute cross score is $1/25$. The stable case passes for both entries. The integer run made 50,000 stable writes without error. At zero actual read error, inserting the first item at its original cue and deleting it at its alternative leaves $(0,0,2)/5$ per cycle. The empty score at the first original cue reaches $8/25$ after cycle four.

#tag[Random signs.] In a separate diagnostic we sampled four catalogues at each size with $rho=0.8$. We optimized the common threshold on each realized score matrix for the uniform metric, giving the readout extra information. At $d=128$, $n=192$ the ordinary split outer product allowed loads 7, 7, 8 and 7 at zero error. Yet at load 32 with fair signs and threshold 0.25 it answered all 49,152 sampled probes correctly. At $d=32$, $n=1024$, no tested expansion supported even one item uniformly, while the same outer-product sampling test answered 223,877 of 262,144 probes correctly. These denominators include blanks. At $d=64,128$ and $n=192$ full-address matching separated all four catalogues at $eta=0.05$ at each size. Matching just 32 bits failed on every one. At $eta=0.28$ none of these finite catalogues passed the tested global separation checks.

For pairs and shifted pairs, all 12 minimum own scores already fall below 0.56. Section 19 explains this limitation. These are finite observations on particular codes and thresholds. Separability of a prefix at a fixed finite length must be checked before relying on the asymptotic archive bound.
#pagebreak()
= 15. Can the device recognize the item?

The bit model cannot tell us whether an encoder will confuse two real descriptions. We used a small controlled English task to test that assumption. A clerk updates locations in a paragraph containing corrections, withdrawals and statements to ignore. Each question gets one final answer. A conditional first asks about an item, then uses its location to choose a second question. The two branches have opposite answers. We supply neither write markers nor extracted names. Sentence punctuation and the syntax of the conditional are available. A learned sentence classifier infers updates. The system reads the query separately. There is no language generation or external answer selection.

Training, validation and testing use disjoint names, materials, object nouns, sentence frames and seeds. Each of 16 test streams per condition starts with 36 entries and includes 130 subsequent operations and 25 distractors. There are 54 questions per stream. The same seeds couple the conditions. A rule-based normalizer recognizes the task grammar, while a fitted token-role model chooses the owner and two attributes by three independent maxima. Both hash their recovered words to 64 signs. We also use raw word features and a version centered by training means for the predicted action and surface form. Everything after encoding uses the 64 signs alone.

#tag[Table 1.] Correct final answers out of 864 per column with the fitted token-role encoder. The four columns respectively keep the possessive, vary only the question, vary questions and writes, and reorder attributes in both. Thresholds or step scales are selected from nine choices per condition on four validation streams. The mutable store cap is 4,096 bytes. The score error is zero here.
#align(center)[#table(columns:(auto,auto,auto,auto,auto),align:(left,center,center,center,center),
[Memory],[Stable],[Question],[Both],[Reordered],
[Split outer product],[619],[814],[858],[319],
[Sampled pairs],[616],[802],[841],[346],
[Pairs with negative offset],[578],[736],[762],[328],
[Sampled triples],[621],[821],[859],[333],
[Dense rehash],[617],[804],[861],[342],
[Delta],[607],[797],[833],[317],
[Learned gated Delta],[615],[805],[834],[309],
[64-bit merging slots],[627],[820],[860],[317],
[32-bit merging slots],[627],[823],[864],[320],
[Latest nearest record],[629],[822],[863],[412],
[Exact equality],[627],[823],[864],[317])]
Cases that appear easier can score lower. Even a possessive can be extracted differently in a question and a statement. The fitted model can select a filler word. In the last column, exact equality missed every one of the 160 untouched questions but got all 96 never-entered blanks. A total score alone conceals this failure.
#pagebreak()
= 16. Results, costs and limits of the replay

#tag[Table 2.] Correct answers with reordered wording and no injected noise. The last column uses the rule-based normalizer and counts two-read questions alone.
#align(center)[#table(columns:(auto,auto,auto,auto,auto,auto),align:(left,center,center,center,center,center),
[Memory],[Raw],[Centered],[Fitted],[Rules],[Rules, chain],
[Total],[864],[864],[864],[864],[192],
[Outer product],[280],[298],[319],[858],[189],
[Triples],[273],[303],[333],[862],[192],
[Gated Delta],[274],[264],[309],[834],[179],
[Latest nearest],[330],[418],[412],[863],[192],
[Exact equality],[192],[192],[317],[864],[192])]
With rules, triples correct six outer-product errors and introduce two. The net gain disappears when one particular stream is omitted. At error amplitude 0.05 with random signs shared across slot comparisons per decision, they correct six and introduce seven. Exact equality stays perfect. With the fitted encoder and reordered wording, the triple expansion corrects 105 errors and introduces 91 at zero noise. The worst stream has 17 of 54 correct. With rules, separately tuned pair and offset systems score 841 and 762. They differ in threshold, features and scale. Section 19 separates these changes. No tested expansion establishes a practical advantage over the simple normalized dictionary.

#tag[Follow-up.] A reordered query can cause the fitted encoder to exchange the roles of material and object. We froze a second test with new seeds and vocabulary before evaluating a repair that sorts the two predicted attributes. Under exact matching, disjoint material and object vocabularies improve from 192 to 296 of 864, with 140 corrections and 36 regressions. With nested containers, a tin in a carton and a carton in a tin are different objects. Sorting now changes 266 to 250, with 57 corrections and 73 regressions. The grammar-aware control still scores 864 in both. Sorting also cannot repair selection of the wrong tokens.

#tag[Costs.] The 1,024 float32 cells consume 4,096 bytes. Triples use another 3,072 fixed bytes of indices. The gate learns five scalars by reverse differentiation through the updates. A 454-slot scan stores 4,086 bytes of keys and values at 64 bits per key plus a count. On one reordered stream with rules, median end-to-end replay times over seven warm trials were 8.48 ms for outer product, 14.17 ms for triples and 7.73 ms for exact matching. Corresponding traced peak allocations were 120,180, 146,156 and 107,903 bytes, including parsed buffers. They exclude the interpreter, existing inputs, fixed arrays and untraced native memory. Timings are descriptive. This comparison caps mutable store size and requests. It does not equalize compute or training. Full grids, costs and failure samples accompany the code.
#pagebreak()
= 17. Relation to prior work

#tag[Edits.] #ref("2612.13272v1")[Hu, Xu, Li, Li and Wang, _Why Edits Erase Untouched Facts_] (8 December 2026) give a deterministic write budget for coupled Delta (Theorem 1), an area-scaling sufficient regime for Exact-Diff with the previous value available (Theorem 2), and mean-square growth under key drift (Theorem 3). Proposition 3 and Appendix A explain why linear self-readout is a unit-step Delta update. Section 7 also treats nonlinear estimation errors. In a score of 0.25 with a threshold of 0.5, a write of one adds coefficient one here and 0.75 under linear self-readout. Their contraction proof uses a shared subsequent evolution in two worlds, while the sign decisions here can depend on the state. Their success over a random final dictionary does not require all its sparse signed subsets to work at once. Section 5.2 and Tables 6, 22 and 23 already compare lookup, merging, aliases and memory costs. Our new question concerns the uniform limit after exact discrete cancellation.

#link("https://proceedings.mlr.press/v284/liu25b.html")[Liu, Qiu, Khan and Katz (NeSy 2025)] already clean up a self-read before subtracting an old binding. #ref("2403.03278")[Raviv, _Linear Codes for Hyperdimensional Computing_] gives dynamic key-value operations and a coherence condition in Theorem 1. #ref("2010.07426v3")[Thomas, Dasgupta and Rosing] give sufficient incoherence criteria for bundling and thresholding in Theorem 2. #ref("2301.10352v2")[Clarkson, Ubaru and Yang] analyze vector symbolic capacity. #ref("2511.01838v2")[Deng and Raviv] use histogram recovery, a different read interface. We use cancellation, coherence sufficiency and the elementary signed row maximum as existing ideas.

#tag[Which capacity?] #ref("2612.03155v1")[Guo et al.] allow chosen representations and quantify over permutations of a value list. A permutation can force cancellations absent with freely repeated signs. Here the two strings per key are sampled after fixing the representations. #ref("2610.09056")[Zhang et al.] separate finite-feature error from exact-key geometry. #ref("2609.09556v3")[Vompa] studies fixed supports. #ref("2605.01192v2")[Borobia, Seguí-Mas and Tormo-Carbó] discuss a rank-trace floor and an affine recovery frontier in the revised paper (Proposition 20 on dimension). A dimension obstruction alone cannot give our converse when $D$ is unlimited. The #ref("2605.01192v1")[first version] has different statements and numbering.

#ref("2605.05189v2")[Barnfield et al., _Sharp Capacity Thresholds in Linear Associative Memory_] (Theorem 1 and Section 3) establish a sharp top-1 threshold for mutually independent Gaussian key and target vectors, allowing a data-dependent memory matrix. Their tail-average margin compares a matched score with the mean of leading competitors. Our competing terms are absolute interferences summed over a freely signed support. A blank must also be recognized. Their threshold cannot be substituted for the one in Theorem 1.

#tag[Scope.] A previous #link("https://github.com/Myles-Li/first-symbol-memory")[first-symbol memory study] uses a fixed reader and shared nonexpansive affine transitions. Its time-horizon energy argument would already fail on stable repeated replacement at orthogonal addresses here. Capacity in this paper counts simultaneous records.
#pagebreak()
= 18. Tools, verification and remaining questions

#tag[Hashing and polynomial methods.] The noise expansion is standard. See #ref("0912.0250")[O'Donnell, Wu and Zhou], Propositions 3.3 and 3.4. Nonnegative squared Fourier weights yield a log-convexity argument for a shared hash. Our two features can have opposite signs. #ref("1703.07867v2")[Aumüller, Christiani, Pagh and Silvestri] study asymmetric distance-sensitive hashing, with collision probabilities as the observable. A bound on expected collision does not directly control sums of extreme signed inner products in one row. #ref("1607.05451")[Goswami, Pagh, Silvestri and Sivertsen] study distance-sensitive approximate membership with different error quantifiers. Prefix comparisons and the counting argument in Section 12 are baselines.

Chebyshev amplification for inner products predates this work. See #ref("1510.02824v3")[Ahle, Pagh, Razenshteyn and Silvestri], Embedding 2, and their discussion of G. Valiant's randomized construction. #ref("1704.02537")[Chattopadhyay and Mande] relate dual polynomials to the approximate spectral norm of symmetric Boolean functions. We use classical polynomial tools. The proposed contribution is the passage from simultaneous success on a sampled catalogue to sharp weak-correlation tests, including the endpoint tilt, and a matching norm-budgeted construction at the order-statistic scale. We make no claim of priority for the individual techniques.

#tag[Formal checks.] The Lean source proves Proposition 2 in projected score coordinates and Proposition 3 for the finite product law. It builds the law from the displayed density, proves its marginals and the required independence, and derives the norm budget, third moment and finite obstruction. It also checks the deterministic block construction given overlap bounds, a tail comparison given a fourth-moment bound, a scalar noise inequality, a repeated-residual identity and two spectral drift bounds, a quadratic coefficient estimate and a bounded independent-sum tail bound. The last estimate with exponent $-m r^2/16$ suffices for order bounds. The sharp proof uses the stronger classical Hoeffding exponent. The mask, asymptotic steps, sharp constants, rank argument, full construction probabilities and experiments have not been formally verified.

#tag[Open questions.] At $n=D=d^2$ and fixed $0<2 eta<rho^3$, can the logarithmic gap in Section 2 be closed? Section 11 settles this for bounded-degree features on either side. For unrestricted features its fourth-moment control can grow exponentially in the degree. The dimension-free result at degree three would permit a larger load than the rank bound here. A separate question is how much a learned address distribution can deviate from independent bit noise while retaining a usable simultaneous certificate. The inventory results provide no evidence for a general improvement to language models.

#tag[Disclosure.] The mathematical development, implementation, experiments, verification and writing used OpenAI Codex. The finite analyses in Sections 19 to 21 were added in revision 1.1.0. No external review or platform acceptance is implied. No third-party weights or records are needed to reproduce the synthetic tests.
#pagebreak()
= 19. Which change moved the answer?

#tag[Post hoc audit.] We replayed every original pair of write and read thresholds for the two quadratic systems on all four wording conditions, four encoders, two noise amplitudes and 16 seeds. Nothing here changes validation choices or the results in Sections 15 and 16. We report the zero-noise reordered comparison at the four settings implicated by those choices. Integer score recurrences independently match every prediction at all nine settings for these two encoders.

#tag[Table 3.] Correct out of 864. $P$ is the original pair arm. $N$ uses the first 1,023 normalized products of the offset arm with a silent final coordinate. $O$ uses the same products and scale, with the final coordinate contributing a negative constant per signed record. The last columns give the numbers corrected and broken when going from $N$ to $O$ at fixed thresholds, counting final answers.
#align(center)[#table(columns:(auto,auto,auto,auto,auto,auto,auto,auto),align:(left,center,center,center,center,center,center,center),
[Encoder],[Write],[Read],[$P$],[$N$],[$O$],[Fixed],[Broken],
[Rules],[0.45],[0.43],[841],[842],[790],[10],[62],
[Rules],[0.45],[0.22],[795],[797],[762],[17],[52],
[Fitted],[0.65],[0.22],[346],[345],[357],[124],[112],
[Fitted],[0.65],[0.43],[331],[336],[328],[99],[107])]
The rule-based systems selected read thresholds 0.43 and 0.22 respectively. Along one path, changing the code first costs 51 answers and changing the threshold next costs 28. Reversing that order gives costs of 46 and 33. No unique 79-answer effect belongs to the negative term. At fixed thresholds, $N$ to $O$ isolates its inclusion in the entire feedback loop. It can change both later writes and final decisions.

With the fitted encoder, the selected systems score 346 and 328. At a common read threshold of 0.22 the offset arm leads the pair arm by 11. At 0.43 it trails by three. Even against the silent arm the direction changes. The large paired churn makes a single net gain misleading. The grid supplies a sensitivity analysis on reused data. Its test maximum is ineligible for selection.

#tag[What the earlier sign scan measured.] Only $rho=0.8$, $eta=0.28$ in that scan falls in the quadratic interval. The 12 minima range from 0.183 to 0.485 for pairs and from 0.122 to 0.483 for shifted pairs. Even a singleton would need its diagonal strictly above $2 eta=0.56$. Thus every one of those catalogues fails before the extremes can test the leading constant. Only four of them even have $n=d^2$. The lower-error sign rows and the language replays do not test the asymptotic doubling prediction either.
#pagebreak()
= 20. A finite preflight check for exact squares

#tag[Post hoc diagnostic.] Fix $rho=0.8$, $eta=7/25$ and $n=d^2$. Use the longest prefix of length $m≤2d$ satisfying $1+binom(m,2)≤d^2$. In this section $m$ denotes the prefix length. Write $v=x^T y/m$ on that prefix. Compare
$ K_0=v^2, quad K_a=(v^2-a)/(1+a), quad a=A/m^2, quad A=floor(m ln d). $
The integer $A$ used in each calculation is recorded. The shift follows the weak-overlap scale on the shorter prefix. Neither kernel samples monomials. The full $2d$ square uses $1+binom(2d,2)$ coordinates and would exceed the budget for $d>1$.

#tag[Implementation.] Expand $v^2$ into a constant $1/m$ and all distinct pair products with coefficient $2/m^2$. Subtract $a$ from the constant, divide all coefficients by $1+a$, and use square roots of absolute coefficients on both sides, putting signs on the reader. The absolute coefficient sum is at most one. The plain square uses the same coordinates with $a=0$. Both may be padded with zeros.

#tag[Stage one, signal.] Put $Q=m^2+A$. A noisy diagonal has numerator $(m-2B)^2-A$ for $B$ binomial with parameters $m,0.1$. An unrelated absolute score has numerator $|(m-2B)^2-A|$ with parameters $m,1/2$. Use denominator $Q$ throughout, with $A=0$ for plain. If $p$ is the probability the noisy diagonal is at most 0.56, all $n$ clear this necessary test with probability $(1-p)^n$. At $d=3072$ the two probabilities are about 0.818 and 0.563. At $d=4096$ they are 0.9977 and 0.9936. Even very high signal survival leaves the blank and interference conditions to check.

#tag[Stage two, simultaneous interference.] Let $D_0$ be a diagonal lower bound with failure at most $1/(200n)$ per item. The original diagonal is no smaller. For the $j$-th largest foreign absolute score in any row choose $u_j$ satisfying
$ binom(n-1,j) Pr(F>u_j)^j ≤ 1/(400 n j (j+1)), $
where $F$ is one unrelated absolute score. Given the query, foreign columns are independent. A union over subsets gives the displayed rank budget. Sum it over $2n$ rows and all ranks, then add the diagonal budget. With probability at least 0.99 all bounds hold simultaneously. With $B_h=sum_(j=1)^h u_j$ and $B_0=0$, any fixed threshold strictly inside
$ (eta+B_s, D_0-eta-B_(s-1)) $
therefore suffices by Proposition 2. An empty interval leaves this certificate inconclusive.
#pagebreak()
= 21. A finite separation and its cost

#tag[Exclusion test.] Select the row with the weakest noisy diagonal in the first $R=floor(n/2)$ pairs. If the diagonal has probability at least $6/R$ of being at most $U$, the selected row exceeds $U$ with probability at most $exp(-6)$. Among the other $n-R$ independent columns count absolute scores at least $q$. Conditional on that row the count is binomial with mean $mu=(n-R) Pr(F≥q)$. For $mu>j$ and $(mu-j)^2≥12mu$, the lower Chernoff bound puts the probability of fewer than $j$ hits below $exp(-6)$. If $U≤2 eta+2j q$, Proposition 2 rules out load $j+1$ and above with probability at least $1-2exp(-6)>0.995$. If $U≤2 eta$ the diagonal alone suffices.

#tag[Table 4.] Each cell gives a sufficient load at 99% confidence and the first load excluded by this calculation at greater than 99.5% confidence. A zero on the left means that no positive load was certified. The intervening loads are unresolved by these tests.
#align(center)[#table(columns:(auto,auto,auto),align:center,
[$d$],[Plain, safe / excluded],[Shifted, safe / excluded],
[4,096],[0 / 4],[0 / 5],
[5,632],[1 / 6],[1 / 9],
[16,384],[8 / 22],[11 / 36],
[65,536],[66 / 100],[97 / 167],
[98,304],[107 / 151],[159 / 256],
[131,072],[149 / 202],[223 / 344])]
#tag[A common load.] At $d=98304$, $m=139023$ and $A=1598183$, the shifted threshold 0.3108 passes the interval test for 159 entries. With denominator 19,328,992,712 the lower diagonal numerator is 12,012,973,138 and the two interference bounds have numerators 594,099,574 and 590,888,508. For the plain square use $j=150$, with $U$ and $q$ given by 12,072,515,625 and 4,173,849 divided by 19,327,394,529. The plain square fails for every threshold at load 159 on the exclusion event. A union bound gives probability above 0.985 for both statements on the same draw. The supplied verifier checks the binomial sums using integers independently of the quantile search.

This is a separation for two fixed kernels. It neither locates the first possible crossover nor measures a twofold finite gain. These kernels have 9,663,627,754 coordinates. A direct dense implementation with nine-bit counters at load 159 uses about 10.1 GiB just for state. The computation used only distributions. No memory of this size was run, and these bounds provide no evidence of a deployment speedup.
