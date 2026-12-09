# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chen–Kato–Brandão’s uniform quantum mutual information contraction question with trivial B

## Original statement

    Let $\mathcal E:C\to C'$ be a finite-dimensional quantum channel with trivial correctable algebra $\mathcal A(\mathcal E)=\mathbb C I_C$. For a bipartite state $\rho_{AC}$, write $\sigma_{AC'}=(\operatorname{id}_A\otimes\mathcal E)(\rho_{AC})$ and $I(A:C)_\rho=S(\rho_A)+S(\rho_C)-S(\rho_{AC})$, where $S$ is the von Neumann entropy.
    
    Does every such channel admit a real $\eta<1$, depending only on $\mathcal E$, such that for every finite-dimensional quantum system $A$ and every state $\rho_{AC}$ one has
    $$
    I(A:C')_\sigma \le \eta\, I(A:C)_\rho?
    $$

## Source or original work

    Chi-Fang (Anthony) Chen, Kohtaro Kato, and Fernando G. S. L. Brandão, “Matrix Product Density Operators: when do they have a local parent Hamiltonian?”, arXiv:2010.14682v3 (13 May 2023). Section III.C, PDF p. 17, discussion after Proposition III.4, “its simpler variant for the mutual information (setting B trivial)”; Conjecture III.1 and Eq. (45) on p. 16 give the channel and quantifiers. Section II.B, p. 9 identifies the specialization, and Sec. II.D, Eq. (22), p. 11 defines the correctable algebra.

## Definitions and assumptions

    The channel is completely positive and trace preserving. For Kraus operators $K_i:C\to C'$ with $\sum_i K_i^\dagger K_i=I_C$, $\mathcal A(\mathcal E)$ is the complex algebra of observables on the whole input space commuting with all $K_i^\dagger K_j$. Each $\rho_{AC}$ is positive semidefinite with trace one and may be singular. The conditioning system $B$ is one-dimensional. The logarithm base scales both sides by the same positive factor.
