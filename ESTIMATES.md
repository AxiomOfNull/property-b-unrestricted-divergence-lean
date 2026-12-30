# Bounds for growing and terminal events

This note describes the argument in [Finish.lean](Barrier/Finish.lean) and the lemmas it uses. The target is divergence for every fixed positive multiplier. The proof provides no numerical rate of divergence.

## Where the estimates enter

Suppose a fixed multiplier $C$ permits arbitrarily large counterexamples. A partial colouring leaves a signed board whose rows still carry their original indices. Live rows on each side have weights $w_i$, and the restriction controls both total weight and contacts through protected vertices. Put $A=40C$. The restriction, the later clock mesh, and the final orientation have different roles. In particular no orientation is fixed by assuming the random experiment produces a preferred witness.

Work at an admissible board, in orientation $c$. Write $F$ for a centre from the opposite side and $E$ for a partner from side $c$. For the ordinary rows, the speed sum $v(F)=\sum_{x\in F}r_x$ differs from $n$ by at most $gn$. Fresh points have speed one. The other points have speed $R=\lceil1/\eta\rceil$. The integer time unit is $W=100k$ and the sample size per coordinate is $D=Wn$. The one-dimensional clock has an atom at zero and mass $r_x/D$ at each positive step in its valid window. The probability of arrival through $s$ is

```math
  \tfrac12(1+\theta_s r_x),\qquad \theta_s=-2U/n+2s/D .
```

The reflected experiment has the same law. Extending the proof window from $T$ to $Z$ changes admissible times but leaves the time functions in `Factory.run` unchanged. All estimates below use the original sample. Product factorizations separate disjoint coordinates or are invoked through the earlier proved conditional comparison.

For $E\cap F=\{x\}$ the two basic accounting facts are

```math
 2^{-|F|}2^{-|E\setminus F|}=2A^2 n w_F w_E,\qquad
 \sum_{F,E:\,|E\cap F|=1} w_F w_E r_x\le161 .
```

[JointControl](Barrier/JointControl.lean) uses `unscale` and the single shared label for the first identity. [GatherCosts](Barrier/GatherCosts.lean) uses `unique_sum`, `speed_contact` and `pay_speed` for the second. At fixed $F$, the map $(x,E)\mapsto E$ is injective on the singleton contacts **as indexed by row**. Equal residual sets in different rows remain distinct. Protected contacts are paid from the restriction bound. These two facts remove both dependence on the number of vertices and the possibility of an extra factor $R$ in the summable tails.

## Growing prescribed triples

Let $s+1$ be the positive minimum of $F$, and $j>100$ the level. Write

```math
 u=s+1+jW,\qquad w=u+W,\qquad d=(s+1-jW)_+.
```

The event supplies three distinct labels, three distinct maxima, and for each late maximum a set of eligible alternatives satisfying its deadline. There are two possible first-slot tests.

* With a small preceding group, the first label is at the minimum. Test the group through $t=s+1+(j-1)W$, with allowance $a=j-1$, and set the low cutoff to $c_0=s+1$.
* With an early first maximum, take $t=s$, $a=0$ and $c_0=s+1-(j-1)W$. A ticket requires the maximum strictly above $d\ge0$. It cannot be at most the truncated cutoff zero. Thus $(j-1)W\le s+1$ here.

[PrescribedWindow](Barrier/PrescribedWindow.lean) retains the corresponding `Rows.Frame`. In particular, $w-c_0$ is at least $jW$ in the first branch and $2jW$ in the second. The map $s\mapsto w-1$ is injective. Each frame tests an existential triple on a common sample. No union over a preselected winning triple occurs.

The earlier [contact integral](Barrier/ContactIntegral.lean) first accounts for the adaptive deadlines, then the realised traces in the ordinary prefix. Its proof uses the weighted trace count, including the low test and the common and rare vertex alternatives. The integrated logarithmic, capped and squared deletion potentials are charged to planted tails. Thus the output is a **single sum over contacts**. This step is essential. A naive sum over three partners has no corresponding total-weight estimate.

Use the contact integral with $n_0=n/2$, $e=400(j+1)$, $Q=n_0\exp(4j)$ and $H=100\exp(2-1.9h)$, with $h=j$ or $2j$ respectively. The board bounds give

```math
 v(E\setminus F)\ge .99n+n_0/e,\qquad
 \Pr(\text{arrival through }w)\le .51 .
```

Here $g\le1/1000$ and $1000(U+Z+1)R\le n$ suffice, even after losing the shared point. In particular `Factory.low_rate` applies. [GrowingScale](Barrier/GrowingScale.lean) proves $QH\ge n_0$ and $\log(n_0+Q)-\log n_0+2\le4(j+1)$.

The density with the group penalty is the survival probability past $s$ less one quarter of the probability in $(s,t]$ (the lower floor is inactive in this band). The product with the exterior arrival probabilities is bounded by `Factory.sharp`. Together with the group generating-function cost, `Factory.combine_tail` yields

```math
 H(4/3)^a\exp(7+2j-.49a)\le100\exp(10-j/20).
```

The factor $H$ is included **once**. [GrowingPrice](Barrier/GrowingPrice.lean) bounds the frame cost times the planted exterior probability times $D$ by

```math
 P_j n_0^2 w_F w_E/H,\qquad
 P_j=e^3\cdot403\cdot\mathrm{overhead}\cdot8A^2\cdot100\exp(10-j/20),
```

where $e$ here denotes the polynomial parameter above. The $n_0^2$ cancels the denominator from the integral. [GrowingIntegral](Barrier/GrowingIntegral.lean) and [GrowingSum](Barrier/GrowingSum.lean) therefore pay at most

```math
 B_j=4\cdot161\cdot288\,e^2\cdot4(j+1)\,P_j
```

for both orientations and both first-slot tests together. In particular $B_j$ is a constant depending only on $A$ times $(j+1)^6\exp(-j/20)$. The sign-screen and fourth-slot estimates are used separately for bounded levels.

## Terminal events

Set $t_0$ to the orientation cut and $j=\min(J,\lfloor(t_0-s-1)/(4W)\rfloor)$. At a terminal failure tested here $j\ge m_0\ge100$. We arrange $t_0\le24JW$. [LevelCount](Barrier/LevelCount.lean) then gives

```math
 s+1+jW\le t_0,\qquad t_0-24(j+1)W\le s<t_0.
```

For $j<J$ the floor controls the interval. At $j=J$ the bound follows from the whole horizon. Consequently at most $24(j+1)W$ indices are charged even at the cap. This deliberately loses a polynomial factor, and avoids any unsummed $\log n$.

Let $a=j$ for a small group and $a=0$ for a premature exterior completion. Put $w=s+1-(j-a)W$. In the second branch, if $s+1<jW$, then every private point of $E$ has rank zero. Its shared point has rank at most $s+1+jW\le 2JW$. Charge the whole row to the early-row union **before** summing the levels. In the other cases $s+1=w+(j-a)W$ holds exactly.

[EndRoute](Barrier/EndRoute.lean) retains the following events.

1. The centre has minimum $s+1$, at most $a$ points through $s+aW$, and the designated shared point arrives by $s+1+jW$.
2. In $E\setminus F$, at most one point remains after $w$, and all arrive by $w+24(j+1)W$. For a small group the first test only asks for points through a time one tick earlier than in the original failure. For a prematurely completed tail all private points already arrived by $w$.

These events read disjoint sets of coordinates. The fixed-label estimate [SingleLabel](Barrier/SingleLabel.lean) accounts for the possibility that the designated label is the minimum itself. Relative to the penalised density product it costs at most $(4/3)^a\,80200(j+1)r_x/D$. For the private part `Deep.pen_price` and `Deep.strip_clock` cost at most $145(j+1)$ times the probability of full arrival by $w$. No additional label count is needed.

[TerminalClock](Barrier/TerminalClock.lean) compares the trends at $s$ and $w$ and keeps the density decrement over $aW$ ticks. After the group factor the exponential is bounded by

```math
 (4/3)^a\exp(7-2(j-a)-.49a)\le\exp(7-j/20).
```

Thus [TerminalPrice](Barrier/TerminalPrice.lean) pays $K_j(n/D)w_Fw_Er_x$ for the fixed contact and minimum, where

```math
 K_j=2A^2\exp(7-j/20)\cdot80200(j+1)\cdot145(j+1).
```

The identity $Wn=D$ cancels the grid factor. [TerminalSum](Barrier/TerminalSum.lean) and [TerminalEvent](Barrier/TerminalEvent.lean) pay $D_j=4\cdot161\cdot24(j+1)K_j$ at level $j$, plus the two early-row terms once in total. Both series have nonnegative summable terms, uniformly in the instance.

## Uniform choices and final budget

Let $\epsilon=1/1024$. Choose the growing cutoff $\ell\ge100$ and terminal cutoff $m_0\ge100$ from [EndTail](Barrier/EndTail.lean), so the two tails and the positive-rank part of the old deep-blocking cost are each at most $\epsilon$. These choices use $A$ alone. In particular they precede the restriction parameters and the averaging width $b$. For fixed $R,H,b$ put

```math
 T=b+(\ell+1)+m_0,\quad J=\lfloor\log(n)/60\rfloor,\quad
 U=20J,\quad Z=T+3J,\quad g=\frac{1}{1000(J+1)}.
```

[LogPhase](Barrier/LogPhase.lean) and [ChooseClock](Barrier/ChooseClock.lean) impose $J\ge T+4m_0+1$ and $J\ge H$. They give $\exp(60J)\le n$ and $\sqrt n\le\exp(30J+30)$. Finitely many inequalities $C'(J+1)^d\le\exp(6J)$ suffice. Their coefficients are fixed before $n$, including dependence on $R$. [JointClock](Barrier/JointClock.lean) checks both radii, the strip width, and the common tolerance. [ClockFit](Barrier/ClockFit.lean) bounds each shifted cut by $24JW$, covers its additional $3JW$ horizon and checks the ordinary rows.

* The early trend times $n$ is $-36J$. The zero trend times $n$ is $-40J$. Even with the linear prefactor both errors are at most $\epsilon$.
* The negative exponent for irregular rows is at least $(40R+36)J$ in magnitude. This follows from the cubic lower bound on $n$ in `Ready.rare`.
* Two strip factors give at most $(225R(J+1))^2 A^2\exp(48J+2)/n$ for multiple overlaps. This tends to zero with the required slack.
* After the board is given choose $k\ge |V|\sum_v r_v$ and $k\ge2\sum_v r_v$, with $k>0$. This makes the collision cost at most $\epsilon$ and supplies the integral mesh. No vertex-count bound occurs in the threshold.

The results [EnvelopeCosts](Barrier/EnvelopeCosts.lean) and [OverlapCost](Barrier/OverlapCost.lean) make these inequalities finite. The account in [FinalAccount](Barrier/FinalAccount.lean) bounds the pending term by $4\epsilon$, twice the jam term by $4\epsilon$, and twice the other costs by $8\epsilon$. Charging the early-row event twice is harmless. The sum is at most $16\epsilon=1/64\le1/8$.

[Finish](Barrier/Finish.lean) supplies every field of `TwoTests`. The averaged-cut proof then gives failure probability at most $1/2$ on one common cut. For a genuinely obstructed board the two active orientation probabilities consequently sum to at least $1/2$. One is at least $1/4$, and the earlier funding argument leaves at least $1/16$ for the required supply. This contradicts the earlier exclusion theorem. The [dependency guide](PROOF.md) locates that part of the argument.
