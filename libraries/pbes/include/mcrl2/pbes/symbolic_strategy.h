// Author(s): Jeroen Keiren
// Copyright: see the accompanying file COPYING or copy at
// https://github.com/mCRL2org/mCRL2/blob/master/COPYING
//
// Distributed under the Boost Software License, Version 1.0.
// (See accompanying file LICENSE_1_0.txt or copy at
// http://www.boost.org/LICENSE_1_0.txt)
//
/// \file mcrl2/pbes/symbolic_strategy.h
/// \brief Strategies of the symbolic parity game solver.

#ifndef MCRL2_PBES_SYMBOLIC_STRATEGY_H
#define MCRL2_PBES_SYMBOLIC_STRATEGY_H

#ifdef MCRL2_ENABLE_SYLVAN

#include <sylvan_ldd.hpp>

namespace mcrl2::pbes_system
{

/// \brief A strategy of one player: the union of products S x T, which allow a vertex in S to move to a successor
///        in T, restricted to the edges of the game. The products are merged into one LDD of interleaved
///        (vertex, successor) pairs.
class symbolic_strategy
{
private:
  sylvan::ldds::ldd m_relation;

public:
  symbolic_strategy()
    : m_relation(sylvan::ldds::empty_set())
  {}

  /// \brief Allows the vertices in S to move to the successors in T.
  void add(const sylvan::ldds::ldd& S, const sylvan::ldds::ldd& T)
  {
    m_relation = sylvan::ldds::union_(m_relation, sylvan::ldds::merge(S, T));
  }

  /// \brief Adds the moves of other.
  void add(const symbolic_strategy& other)
  {
    m_relation = sylvan::ldds::union_(m_relation, other.m_relation);
  }

  /// \returns The strategy as a relation of interleaved (vertex, successor) pairs.
  const sylvan::ldds::ldd& relation() const
  {
    return m_relation;
  }
};

} // namespace mcrl2::pbes_system

#endif // MCRL2_ENABLE_SYLVAN

#endif // MCRL2_PBES_SYMBOLIC_STRATEGY_H
