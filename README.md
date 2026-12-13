# Effective rational Szpiro, area height and Tamagawa product bounds

For a globally minimal integral Weierstrass equation with nonzero discriminant, a single explicit scale controls its invariants, area-defined Faltings height and product of local indices. **All three rational bounds are unconditional.** The local argument bounds the index at every prime, including 2 and 3, without running through Kodaira types. The separate number-field estimates assume field abc with specified constants.

[Five statements](SzpiroChallenge.lean) · [Solution imports](SzpiroKO/Solution.lean) · [Source records](formalization.yaml)

## Rational bounds

Let $W$ be a globally minimal Weierstrass equation over $\mathbb Z$ with $\Delta\ne0$. Global minimality means that no integral equation obtained by a rational variable change has smaller absolute discriminant. Write $N$ for the conductor defined below. For any natural number $n$, including zero, put

$$
\varepsilon=\frac1{n+6},\qquad
B=6\left(K_{\rm EV}(n)(36N)^{1+\varepsilon}\right)^{1/(2(1-5\varepsilon))}.
$$

The following statements in the namespace `SzpiroKO` hold unconditionally.

* [effective_rational_szpiro](SzpiroKO/Size.lean) gives $M=\max(|c_4|^3,c_6^2,1728|\Delta|)\le B^{12}$.
* [effective_rational_faltings_height](SzpiroKO/Faltings.lean) gives $-\tfrac12\log A\le\log B$, where $A=2\int_{\mathbb C}|4z^3+b_2z^2+2b_4z+b_6|^{-1}\,d\mathrm{vol}(z)$ uses plane Lebesgue measure.
* [component_bound_all_primes](SzpiroTamagawa/Solution.lean) gives $1\le i_p\le\max(4,v_p(|\Delta|))$ for every prime $p$, where $i_p$ is the subgroup index defined below.
* [effective_rational_tamagawa_unconditional](SzpiroTamagawa/Solution.lean) gives $\prod_p i_p\le (2k)^{2^k}B^{12/k}$ for every integer $k\ge1$.

The library lemma [K_EV_primrec](SzpiroKO/Computability.lean) proves primitive recursiveness of the integer function $K_{\rm EV}$ by composing addition, multiplication and exponentiation.

All logarithms are natural. The [constant](SzpiroKO/Constants.lean) is enormous. With $t=n+7$, define

$$
s=2^{10^{10}\cdot 3\cdot10^4 t},\quad
S=(2^{2^{s^2}})^{200},\quad
k=2^{2\cdot 3^{3^{3^S}}},\quad
T=3^{3^{(k^2)^2\,3^k}},\quad K_{\rm EV}(n)=3^{300+12T}.
$$

Levent Alpöge's [statements](https://alpo.ge/statements_only.tar.gz) prescribe $T_3(12(n+5)+90)$, where $T_0(x)=x$ and $T_{i+1}(x)=2^{T_i(x)}$. Our constant is **larger**. Indeed $s>T_1(12(n+5)+90)$, so $S>T_3(12(n+5)+90)$ and $K_{\rm EV}(n)>S$. This comparison of formulas is informal. Neither complete archive statement is claimed.

### How the conductor enters

At each prime $p$, consider integral models over $\mathbb Z_p$ obtained by a $\mathbb Q_p$ variable change and satisfying one of the [Tate coefficient tests](SzpiroKO/Archive.lean). For a model $V$ and label $\kappa$, let $r(\kappa)$ be the tabulated component count. Take the infimum $f_p$ in the naturals of all natural $f$ satisfying $f+r(\kappa)=v_p(\Delta_V)+1$ for such a pair. Then $N=\prod_p p^{f_p}$. The empty infimum here is zero. We make no identification of this definition with an independently defined Galois conductor.

[Conductor](SzpiroKO/Conductor.lean) shows that primes outside $\Delta$ have exponent zero, giving finite support and $N>0$. For $p\ge5$, [Minimal](SzpiroKO/Minimal.lean) excludes simultaneous divisibility of $c_4,c_6$ by $p^4,p^6$. [Tate](SzpiroKO/Tate.lean) and [Star](SzpiroKO/Star.lean) construct a witness using the short equation with coefficients $-27c_4,-54c_6$. At a bad prime in this range, `ogg_lower` gives $f\ge1$ for every witness, and $f\ge2$ if $p\mid c_4$. At bad primes 2 and 3 we do not need or prove existence of a witness. The estimates absorb those primes separately.

Set $g=\gcd(c_4^3,c_6^2)$. If either invariant vanishes, $M=g$ and [whole_content](SzpiroKO/Content.lean) gives $g\le6^{36}N^5$. Otherwise put $a=c_4^3/g$ and $q=c_6^2/g$. These integers are coprime and $(a-q)g=1728\Delta$. The key estimate in `content_rad` gives

$$g\,\operatorname{rad}|aq(a-q)|\le6^{36}N|c_4c_6|,$$

where the radical multiplies distinct prime divisors. [Granville](SzpiroKO/Granville.lean) imports `Solution` from [GranvilleRidout](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7) and applies `EffectiveGranville.effective_granville_additive` to $X^2-X$ homogenized to degree three with error $1/(n+7)$. The value is $aq(a-q)$. For $R=\mathrm{granvilleCutoff}(3,n+7)$ the resulting bound is

$$\log\max(|a|,|q|)\le(1+\varepsilon)\log\operatorname{rad}|aq(a-q)|+12R.$$

The same file proves $300+12R\le\log K_{\rm EV}(n)$. Since $|c_4c_6|\le M^{5/6}$, [log_key](SzpiroKO/Size.lean) obtains $(1-5\varepsilon)\log M/6\le\log K_{\rm EV}(n)+(1+\varepsilon)\log N$. This implies the stated size bound.

[Period](SzpiroKO/Period.lean) proves integrability using simple roots and decay at infinity. On the disk of radius $B^2$ centered at $-b_2/12$ the cubic has norm at most $6B^6$. Its zeros have measure zero, so [area_lower](SzpiroKO/Faltings.lean) gives $A\ge B^{-2}$.

## Local indices

For an integral equation let $i_p$ be the index in the p-adic point group of the subgroup generated by `nonsingularPoints`. This set excludes finite points with integral abscissa for which both partial derivatives vanish modulo $p$. Mathlib assigns zero to an infinite index. The lower bound rules that out. We use precisely this subgroup convention and make no separate comparison with a Néron component group.

The numerical ceiling is classical for Tamagawa numbers, as illustrated by [Trbović, Table 1](https://doi.org/10.1016/j.jnt.2021.09.007). Here is the direct coordinate argument in Lean. Write $e=v_p(|\Delta|)$.

* If $e<2$, [index_simple](SzpiroKO/Tamagawa.lean) gives $i_p=1$. Translating a point with singular reduction to the origin forces $a_6=0$ and $p\mid a_3,a_4$, hence $p^2\mid\Delta$.
* Otherwise [Chords](SzpiroTamagawa/Chords.lean) represents each nonzero quotient class by a point with integral coordinates and both partials divisible by $p$. Their abscissas coincide modulo $p$. If a sum or difference stays outside the subgroup, the slope is integral and reduces to a root of $t^2+a_1t-(a_2+3x_P)$.
* When the quadratic has nonzero discriminant modulo $p$, [Depth](SzpiroTamagawa/Depth.lean) uses the common divisibility order $r$ of the two partials, meaning the largest order dividing both. Then $2r\le e$, strictly if doubling the class gives a nonzero class. Distinct classes with equal depth must be opposites. [Count](SzpiroTamagawa/Count.lean) labels the classes injectively by integers from $0$ through $e-1$, using $r$ or $e-r$ according to an ordering of opposite classes.
* With a repeated root, [Triple](SzpiroTamagawa/Triple.lean) shows that four distinct nonzero classes would force all four abscissas to coincide modulo $p^2$. Translation and shear would then make the five coefficients divisible by $p,p^2,p^3,p^4,p^6$, respectively. [Minimal](SzpiroTamagawa/Minimal.lean) lifts the change parameters modulo $p^6$ to integers, contradicting global minimality. Thus the quotient has at most four elements.

This [local proof](SzpiroTamagawa/ComponentBound.lean) never needs to invert 2 or 3. The discriminant hypothesis matters. For $y^2=x^3+50x^2$, [SzpiroTamagawa.Node.counterexample](SzpiroTamagawa/Degenerate.lean) shows that minimizing $|\Delta|$ alone is insufficient. Here $\Delta=0$, the index at 5 is six and Lean's factorization of zero gives exponent zero.

The index-one case gives finite support. Put $L(e)=1$ for $e<2$ and $L(e)=\max(4,e)$ otherwise. For positive integers $D,k$, [divisor_product_real](SzpiroKO/Divisors.lean) gives

$$\prod_{p\mid D}L(v_p(D))\le (2k)^{2^k}D^{1/k}.$$

Only primes below $2^k$ incur the extra factor $2k$ in the local estimate. Apply this to $D=|\Delta|\le B^{12}$. The [product proof](SzpiroTamagawa/Solution.lean) supplies the component hypothesis of [effective_rational_tamagawa_bound](SzpiroKO/Tamagawa.lean) from the all-prime theorem.

## Conditional bounds over number fields

Let $F$ have absolute degree $d$, let $D_F=\log|\mathrm{disc}(F)|/d$, and let $h$ be absolute logarithmic height. For $x\ne0,1$ let $R_F(x)$ be the sum of log norms of finite primes where $x$ or $x-1$ is a nonunit, divided by $d$. Set it to zero at 0 and 1. For a natural-valued function $C(d,n)$, `FieldAbc C` assumes for every such field, every natural $n$ and every $x\ne0,1$ that

$$h(x)\le(1+1/(n+1))(R_F(x)+D_F)+C(d,n).$$

For any Weierstrass equation over $F$ with nonzero discriminant, let $L$ be the normalized log norm of its minimal discriminant. Let $U$ be the analogous tame conductor term. At each prime its exponent is zero for minimal discriminant order zero, one otherwise if some minimizing integral model has unit $c_4$, and two in the remaining case. Write $j=c_4^3/\Delta$ and $H=L+d^{-1}\sum_{\sigma:F\to\mathbb C}\log\max(1,|\sigma(j)|)$.

[Field](SzpiroKO/Field.lean) proves `field_szpiro_of_abc`. Under this hypothesis, for every natural $m$, each of $L,h(j),H$ is bounded above by

$$(6+1/(m+1))(U+D_F)+7C(d,36m+40)+72.$$

[FieldModel](SzpiroKO/FieldModel.lean) obtains a minimizing local model. [FieldLocal](SzpiroKO/FieldLocal.lean), [FieldHeight](SzpiroKO/FieldHeight.lean) and [FieldSum](SzpiroKO/FieldSum.lean) combine valuation estimates with the height decomposition. For $x=j/1728$, `sharp_radical` proves $L,h(j)\le H$ and

$$H-h(j)+6R_F(x)\le6U+16\log 6+5h(x)+3\log 2.$$

The proof applies abc at $36m+40$, treating $x=0,1$ separately in `abc_extended`, and eliminates the radical in `absorb_field`.

[FieldArchive](SzpiroKO/FieldArchive.lean) converts the restricted-sum hypothesis `AbcField` to `FieldAbc`. Its two applications are conditional.

* `field_sharp` gives all three bounds for $C(d,n)=2^{2^{((d+3)!)^{160}(n+2)^2}}$.
* `field_original` gives the discriminant bound for $C(d,n)=T_{100(d+1)}(d+n)$. Independently, [constantComputable](SzpiroKO/Computability.lean) proves computability of $(d,m)\mapsto7C(d,36m+40)+72$ for this choice by primitive recursion on the tower height.

## Provenance and verification

These are adaptations of the two Szpiro formulations in Levent Alpöge's December 7, 2026 statement archive. Priority is unknown. [formalization.yaml](formalization.yaml) identifies the source files and historical background in Szpiro, Ogg, Tate, Faltings and Granville. The rational argument uses the integer probe obstruction and Witt-ring methods from OpenAI's work via GranvilleRidout's [adapted OAI sources](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/THIRD_PARTY_NOTICES.md). The field reduction imports no OAI modules. The existential constant in OpenAI's [sharp_higher_abc statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SharpHigherABC.lean) is not used to supply the explicit field hypotheses.

The integer majorant adapts Sigurd Høystad's rank-two bridge. Parts of the local model and height arguments adapt his MathMoonshots Dir4C bridge. Under Sigurd Høystad's direction, Gemini Neon and GPT 6.3 Astra contributed to mathematical exploration, Lean proofs, documentation and verification.

With Lean 4.35.0 and the [pinned dependencies](lake-manifest.json), run

```sh
lake --wfail build
lake --wfail build SzpiroChallenge
lake comparator
```

The default target checks the solution and [namespace audit](SzpiroKO/Audit.lean) with warnings treated as errors. The independent challenge uses five private specifications to state the comparison goals. No proof module imports the challenge. [Lake Comparator](comparator.json) selects the four unconditional rational results and the general conditional field transfer. It checks the solution against these statements and permits only `propext`, `Classical.choice` and `Quot.sound`. The [manual workflow](.github/workflows/palomar-preflight.yml) runs full hosted mechanical preflight.

Author and responsible maintainer — Sigurd Høystad. [Apache-2.0](LICENSE).
