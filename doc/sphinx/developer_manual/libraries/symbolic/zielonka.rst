Zielonka
--------

The standard Zielonka solving algorithm requires that every vertex has an outgoing edge.
If this is the case then the graph is called *total*.
We can achieve this by extending every disjunctive PBES equation with :math:`\textsf{true} \land X_\textsf{false}` where :math:`X_\textsf{false}` is defined as :math:`\mu X_\textsf{false} = \textsf{true} \land X_\textsf{false}` and similarly for the conjunctive PBES equations with :math:`X_\textsf{true}`.
However, adding these unnecessary transitions can be costly.

Therefore, if we perform the deadlock detection we can avoid extending the PBES and obtain a total graph by performing the preprocessing step described below.
Every disjunctive vertex that is a deadlock is won by player odd (previously indicated by a transition to :math:`X_\textsf{false}`) and every conjunctive vertex that is a deadlock by player even.
If we compute the attractors to these won vertices then the resulting graph is total and can be used in the Zielonka algorithm as shown below.

.. rst-class:: mcrl2_pseudocode

   .. math::
      :nowrap:
      :label: preprocess_algorithm

      \begin{algorithmic}[1]
      \Function{Preprocess}{$V, D, W_0, W_1$}
        \State {$W'_0 \gets W_0 \cup (D \cap V_1)$}
        \State {$W'_1 \gets W_1 \cup (D \cap V_0)$}

        \State {$W'_0 \gets \attr{0}{W'_0, V}$}
        \State {$W'_1 \gets \attr{1}{W'_1, V}$}

        \State \Return $V \setminus (W'_0 \cup W'_1)$
      \EndFunction
      \end{algorithmic}

With the standard Zielonka algorithm defined below:

.. rst-class:: mcrl2_pseudocode

   .. math::
      :nowrap:
      :label: zielonka_algorithm

      \begin{algorithmic}[1]
          \Function{Zielonka}{$V$}
              \If {$V = \emptyset$}
                  \State \Return {$\emptyset, \emptyset$}
              \EndIf
              \State $m:=\min (\{r(v)\mid v\in V\})$
              \State $\alpha := m \bmod 2$
              \State $U:=\{v\in V\mid r(v)=m\}$
              \State $A := \attr{\alpha}{U,V}$
              \State $W_{0}^{\prime },W_{1}^{\prime}:= \textsc{Zielonka}(V\setminus A)$
                  \If {$W_{1-\alpha }^{\prime }= \emptyset$}
              \State $W_{\alpha },W_{1-\alpha }:=A\cup W_{\alpha }^{\prime},\emptyset$
              \Else
                  \State $B := \attr{1-\alpha}{W_{1-\alpha }^{\prime }, V}$
                  \State $W_{0},W_{1}:=\textsc{Zielonka}(V\setminus B)$
                  \State $W_{1-\alpha } := W_{1-\alpha }\cup B$
              \EndIf
              \State \Return $W_{0},W_{1}$
          \EndFunction
      \end{algorithmic}


Solving with strategies
~~~~~~~~~~~~~~~~~~~~~~~

This algorithm is extended with keeping track of strategies as described by Friedmann [1]_. A strategy here is simply a relation between vertices, as such can be efficiently overapproximated using symbolic algorithms.

.. rst-class:: mcrl2_pseudocode

   .. math::
      :nowrap:

      \begin{algorithmic}[1]
        \Function {\textsc{SolveRecursive}}{$V$}
            \State \textbf{if} {$ V = \emptyset$} \textbf{then} \Return {($\emptyset$,\ $\emptyset$,\ $\emptyset$,$\emptyset$)}
            \State $m := \min(\{r(v) \mid v \in V\})$
            \State $\alpha := m \mod 2$
            \State $U := \{ v \in V \mid r(v) = m\}$
            \State $A,S :=$ \textsc{Attr$_{\alpha}$}{$(U, V)$}
            \State $W_{0}', W_{1}', S_{0}', S_{1}' := {\textsc{SolveRecursive}}{(V \setminus A)}$
            \If {$W_{1-\alpha}' = \emptyset$}
                \State $W_\alpha,W_{1 - \alpha} := A \cup W_{\alpha}', \emptyset$
                \State $S_\alpha := S \cup S_{\alpha}'\cup \{(u,v) \mid u \in U, v \in V\}$
                \State $S_{1 - \alpha} := \emptyset$
            \Else
                \State $B,S_B := $\textsc{Attr$_{1 - \alpha}$}{$(W_{1 - \alpha}', V)$}
                \State $W_0, W_1, S_0, S_1 := {\textsc{SolveRecursive}}{(V \setminus B)}$
                \State $W_{1 - \alpha} := W_{1 - \alpha} \cup B$
                \State $S_{1 - \alpha} := S_{1 - \alpha}' \cup S_B \cup S_{1 - \alpha}$
            \EndIf
            \State \Return {$W_0, W_1, S_0, S_1$}
        \EndFunction
      \end{algorithmic}


Strategy representations
~~~~~~~~~~~~~~~~~~~~~~~~

Every strategy that the solver computes is built from *layers* :math:`(S_i, T_i)`, where
:math:`S_i` and :math:`T_i` are sets of vertices. A layer allows a vertex in :math:`S_i` to move
to a successor in :math:`T_i`. The strategy of player :math:`p` is the non-deterministic strategy
:math:`\sigma_p = \bigcup_i (S_i \times T_i) \cap E`. The class ``symbolic_strategy`` stores it in
one of two ways (option ``--strategy-representation`` of ``pbessolvesymbolic``):

* ``relation`` (default): the union of the products :math:`S_i \times T_i` as one LDD of
  interleaved (vertex, successor) pairs (``merge``). For large games this LDD can become very large.
* ``layers``: the list of pairs :math:`(S_i, T_i)`. Nothing is merged; the strategy of a vertex is
  determined only when it is needed. This requires that the :math:`S_i` are pairwise disjoint,
  which Debug builds assert. Then for a vertex :math:`x \in S_i` the allowed moves are
  :math:`T_i \cap E(x)`, exactly as in the relation.

Both representations give the same strategy: the layers, merged, are equal to the relation
(this is tested in ``pbesreach_test``). The arguments below show that every play that starts
in :math:`W_p` and is consistent with :math:`\sigma_p` is won by :math:`p`. Since this holds for
*all* consistent plays, any refinement of :math:`\sigma_p` is winning too. In particular, keeping
one successor per vertex (``rewrite_psi`` in the second instantiation) is sound.

It is *not* enough to allow every successor in the winning region. For example, an attractor
strategy must decrease the attractor rank. Otherwise player :math:`p` can stay forever
in :math:`A \setminus U` and see only bad priorities there. The sets :math:`T_i` keep this information.

Below, :math:`p` is the player of the strategy, and :math:`q = 1 - p` is the opponent. A strategy
returned for :math:`p` with winning set :math:`W_p` has these properties:

(L1) every :math:`T_i \subseteq W_p`, and every :math:`x \in S_i \cap V_p` has an edge into :math:`T_i`;

(L2) the :math:`S_i` are pairwise disjoint and :math:`S_i \cap V_p \subseteq W_p`;

(L3) every play from :math:`W_p` that is consistent with :math:`\sigma_p` is won by :math:`p`.

**Attractors** (``safe_attractor``). Let :math:`F_{-1} = U` and let :math:`F_k` be the vertices
added in iteration :math:`k`. Without chaining, iteration :math:`k` adds the layer
:math:`(P_k \cap V_p, F_{k-1})`, where :math:`P_k` are the vertices outside the attractor with a
successor in :math:`F_{k-1}`. A vertex of :math:`q` is added in iteration :math:`k` only if it is
complete (not in :math:`I`) and all its successors in :math:`V` are in :math:`Z_{k-1}`. So every
move of :math:`p` and every move of :math:`q` from rank :math:`k` goes to a lower rank, and every
consistent play reaches :math:`U` (or the early termination set) in finitely many steps.

With chaining, iteration :math:`k` handles the groups one after another. Let :math:`F_{k-1}^g` be
the frontier :math:`F_{k-1}` together with the vertices of :math:`p` that were chained before group
:math:`g`. The layer for group :math:`g` is :math:`(P^g \cap V_p \setminus F_{k-1}^g, F_{k-1}^g)`.
The rank is the pair (iteration, group step), ordered lexicographically. A move of :math:`p`
decreases this rank. A vertex of :math:`q` added in iteration :math:`k` has all its successors
outside :math:`V \setminus Z_{k-1}`, which is the candidate set before the chained vertices were added.
So its moves also decrease the rank.

The layers are disjoint because every candidate of :math:`p` is chained, so it is added to
:math:`F_{k-1}^{g}` and is not a candidate again. This holds in ``safe_attractor``, where the
chaining set :math:`W` contains all candidates of :math:`p`. It does not hold in
``safe_control_predecessors`` (forced cycles) and ``safe_monotone_attractor``. There, chaining is
restricted to a smaller set :math:`W`, so a candidate outside :math:`W` could get a layer in
several groups. These two functions only need the vertex set, so they do not compute a strategy.

**Zielonka** (``zielonka``), on a total game :math:`V`, by induction on :math:`|V|`. Properties
L1 to L3 hold in the game restricted to :math:`V`. Because :math:`T_i \subseteq W_p \subseteq V`,
a strategy of a subgame never leaves that subgame.

* Case :math:`W'_{1-\alpha} = \emptyset`: :math:`\sigma_\alpha = \sigma_A \cup \sigma'_\alpha \cup
  \{(U \cap V_\alpha, V)\}`. The sources lie in :math:`A \setminus U`, :math:`V \setminus A` and
  :math:`U`, so they are disjoint. Because :math:`V` is total, the vertices in :math:`U` have a
  successor in :math:`V`. Suppose a play visits :math:`A` infinitely often. Then it also visits
  :math:`U` infinitely often, because the attractor ranks decrease. The minimal priority :math:`m`
  of :math:`U` has the parity of :math:`\alpha`, so :math:`\alpha` wins. Otherwise the play
  eventually stays in :math:`V \setminus A` and is consistent with :math:`\sigma'_\alpha`, which
  wins everywhere there.
* Otherwise: :math:`\sigma_{1-\alpha} = \sigma'_{1-\alpha} \cup \sigma_B \cup \sigma''_{1-\alpha}`
  and :math:`\sigma_\alpha = \sigma''_\alpha`. The sources lie in :math:`W' = W'_{1-\alpha}`,
  :math:`B \setminus W'` and :math:`V \setminus B`. :math:`V \setminus A` is an
  :math:`\alpha`-trap in :math:`V`. :math:`W'` is an :math:`\alpha`-trap in :math:`V \setminus A`,
  so it is an :math:`\alpha`-trap in :math:`V`. :math:`\sigma'_{1-\alpha}` stays in :math:`W'`, so a
  play that enters :math:`W'` stays there and is won by :math:`1-\alpha`. From :math:`B \setminus W'`
  the play reaches :math:`W'` in finitely many steps. In :math:`V \setminus B`, which is a
  :math:`(1-\alpha)`-trap, the play either stays and is won by induction, or :math:`\alpha` moves
  into :math:`B`. The strategy :math:`\sigma'_\alpha` of the first recursive call is discarded. It
  only wins in :math:`V \setminus A`, and its vertices can be won by :math:`1-\alpha` in :math:`V`.

**Sinks and total graph** (``compute_total_graph``). A sink of :math:`q` is added to :math:`W_p`
without a layer: a play that ends there is won by :math:`p`. Then the attractor to :math:`W_p` adds
layers as described above.

**Stages** (on-the-fly solving with ``-s1`` to ``-s4`` and ``-s7``, and the final solve). The
solver extends the winning sets in stages: :math:`W_p^0 \subseteq W_p^1 \subseteq \dots`. Stage
:math:`j` adds layers with sources in :math:`D^j = W_p^j \setminus W_p^{j-1}` and targets in
:math:`W_p^j`. These sources are disjoint from the earlier ones. Assume that for every stage

(a) a vertex of :math:`q` in :math:`D^j` has all its successors, in the full game, in :math:`W_p^j`;

(b) a play that stays in :math:`D^j` forever and is consistent with the layers of stage :math:`j` is won by :math:`p`.

Then :math:`\sigma_p` is winning from :math:`W_p`. A consistent play never leaves :math:`W_p^j`,
and the stage of the current vertex never increases. So the play eventually stays in one
:math:`D^j`, and :math:`p` wins by (b), since parity conditions do not depend on a finite prefix.

(a) holds because every winning set is computed safely. The attractors never add incomplete
vertices of :math:`q`. ``partial_solve`` runs Zielonka for :math:`p` only on
``compute_safe_vertices(p)``. That is the complement in :math:`V_{total}` of the :math:`q`-attractor
to the incomplete vertices of :math:`q` and to the incomplete vertices without known successors.
Its vertices of :math:`q` are complete and have no edge into the removed part. In
:math:`V_{total}`, a vertex of :math:`q` has no edge into :math:`W_q`, because otherwise the
:math:`q`-attractor in ``compute_total_graph`` would contain it. So its successors outside
:math:`V_{total}` lie in earlier sets :math:`W_p`. The other result of each Zielonka run on a safe
set, the winning set and strategy of the opponent, is discarded.

(b) holds for an attractor stage, because no play stays in it, and for a Zielonka stage by
the argument above. For solitaire cycles (``detect_solitair_cycles``), :math:`U` contains vertices
of :math:`p` with priorities of parity :math:`p`, each with a successor in :math:`U`. The layer
:math:`(U, U)` keeps the play in :math:`U`. For forced cycles (``detect_forced_cycles``), every
vertex in :math:`U` has a priority of parity :math:`p`. Every vertex of :math:`p` in :math:`U` has a
successor in :math:`U`, and every vertex of :math:`q` in :math:`U` is complete and only has
successors in :math:`U`. The layer :math:`(U, U)` also contains these vertices of :math:`q`, but
they are never looked up as vertices of :math:`p`. In both cases an attractor stage to :math:`U`
follows. Fatal attractors (``-s5``, ``-s6``) compute no strategies. ``pbessolvesymbolic`` falls back
to ``-s0`` when it needs a strategy.

**Consumers.** The second instantiation (``rewrite_star_substitution`` in ``pbessolvesymbolic``)
looks up, for a vertex :math:`X` of the winner, the layer :math:`i` with :math:`X \in S_i`. It uses
a binary tree of the unions of the :math:`S_i`. It keeps exactly the closed successors :math:`Y`
with :math:`Y \in T_i`. If there is no such layer, no successor is kept, as with an empty row of
the relation. All visited vertices of the winner are in :math:`W_p`: the initial vertex is,
:math:`T_i \subseteq W_p`, and by (a) the opponent cannot leave :math:`W_p`. ``--check-strategy``
(``apply_strategy``) works on relations: the layers are merged into the relation for that check
only.

References
~~~~~~~~~~

.. [1] Oliver Friedmann: *Recursive algorithm for parity games requires exponential time*. RAIRO Theor. Informatics Appl. 45(4): 449-457 (2011) `DOI <https://doi.org/10.1051/ita/2011124>`_
