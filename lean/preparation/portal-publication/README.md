# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cographs determined by their Seidel spectrum

## Original statement

    Which finite cographs are determined up to graph isomorphism by their Seidel spectrum?
    
    Call a cograph $G$ Seidel-determined if every finite simple graph $H$ with the same Seidel spectrum as $G$ is isomorphic to $G$. Show that a finite cograph on $n$ vertices is Seidel-determined if and only if $n\leq 1$.

## Source or original work

    Pallabi Manna, Santanu Mandal, Fernando C. Tura. The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix. 2026. Section Fourteen, Open Problem Fourteen dot Five, second clause, printed page twenty-three. The same classification question appears in the Seidel part of the second question in Open Problem Fourteen dot Seven.

## Definitions and assumptions

    A cograph is a finite simple undirected graph with no induced path $P_4$ on four vertices. The Seidel setting includes disconnected cographs. Under the forbidden induced subgraph definition the empty graph is included. For cographs of positive order the bound singles out the one-vertex graph.
    
    For a graph $G$, use $S(G)=J-I-2A(G)$, where $J$ is the all-ones matrix, $I$ is the identity matrix and $A(G)$ is the adjacency matrix. Equality of Seidel spectra counts eigenvalues with multiplicity. Equivalently, the real Seidel matrices have the same characteristic polynomial. This equality fixes the order, so both graphs can be represented on the same labelled vertex set.
